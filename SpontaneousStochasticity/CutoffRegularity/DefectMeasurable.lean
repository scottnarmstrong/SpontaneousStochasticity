module

public import Algsuperdiff.Section4.Support.ErrorAtoms
import SpontaneousStochasticity.CoarseObservables.DefectContinuity
import SpontaneousStochasticity.CoarseObservables.CutoffAgreement
import SpontaneousStochasticity.CoarseObservables.LocalCutoffProperties
import SpontaneousStochasticity.CoarseObservables.Annealed
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
import Mathlib.Topology.ContinuousMap.SecondCountableSpace

/-! # Measurability of the literal cutoff defects

Pass from continuous restrictions on compact cube closures to the
space of bounded coefficients used by the multiscale continuity theorem.
-/

public section

namespace SpontaneousStochasticity.CutoffRegularity

open Algsuperdiff.Section3 Algsuperdiff.Section3.Observable Algsuperdiff.Section4.Support
open Homogenization Homogenization.Book.Ch02 MeasureTheory Set
open SpontaneousStochasticity.CoarseObservables
open scoped ENNReal Matrix.Norms.Elementwise

variable {d : ℕ}

local instance : NormedAddCommGroup (Mat d) := Matrix.normedAddCommGroup

local instance : TopologicalSpace.PseudoMetrizableSpace (Mat d) :=
  inferInstanceAs (TopologicalSpace.PseudoMetrizableSpace (Fin d → Fin d → ℝ))

local instance : SecondCountableTopology (Mat d) :=
  inferInstanceAs (SecondCountableTopology (Fin d → Fin d → ℝ))

noncomputable local instance (U : Set (Vec d)) [CompactSpace (closure U)] :
    NormedAddCommGroup C(closure U, Mat d) := ContinuousMap.instNormedAddCommGroup

private noncomputable def extendCubeField (U : Set (Vec d))
    (k : C(closure U, Mat d)) (x : Vec d) : Mat d := by
  classical
  exact if hx : x ∈ closure U then k ⟨x, hx⟩ else 0

private theorem extendCubeField_apply (U : Set (Vec d))
    (k : C(closure U, Mat d)) {x : Vec d} (hx : x ∈ closure U) :
    extendCubeField U k x = k ⟨x, hx⟩ := by
  rw [extendCubeField, dite_eq_left hx]

private theorem measurable_extendCubeField (U : Set (Vec d)) (k : C(closure U, Mat d)) :
    Measurable (extendCubeField U k) := by
  let e : closure U → Vec d := Subtype.val
  have he : MeasurableEmbedding e := MeasurableEmbedding.subtype_coe isClosed_closure.measurableSet
  have h := he.measurable_extend k.continuous.measurable (measurable_const (a := (0 : Mat d)))
  suffices Function.extend e k (fun _ => 0) = extendCubeField U k by rwa [← this]
  funext x
  by_cases hx : x ∈ closure U
  · rw [extendCubeField_apply U k hx]
    exact he.injective.extend_apply _ _ ⟨x, hx⟩
  · rw [extendCubeField, dite_eq_right hx]
    exact Function.extend_apply' _ _ _ (by rintro ⟨z, rfl⟩; exact hx z.2)

private theorem memLp_extendCubeField (U : Set (Vec d)) [CompactSpace (closure U)]
    [IsFiniteMeasure (volumeMeasureOn U)] (hU : MeasurableSet U) (k : C(closure U, Mat d)) :
    MemLp (extendCubeField U k) ∞ (volumeMeasureOn U) := by
  refine MemLp.of_bound (measurable_extendCubeField U k).aestronglyMeasurable ‖k‖ ?_
  filter_upwards [ae_restrict_mem hU] with x hx
  rw [extendCubeField_apply U k (subset_closure hx)]
  exact ContinuousMap.norm_coe_le_norm _ _

private noncomputable def cubeFieldToLp (U : Set (Vec d)) [CompactSpace (closure U)]
    [IsFiniteMeasure (volumeMeasureOn U)] (hU : MeasurableSet U) (k : C(closure U, Mat d)) :
    Lp (Mat d) ∞ (volumeMeasureOn U) :=
  (memLp_extendCubeField U hU k).toLp (extendCubeField U k)

private theorem continuous_cubeFieldToLp (U : Set (Vec d)) [CompactSpace (closure U)]
    [IsFiniteMeasure (volumeMeasureOn U)] (hU : MeasurableSet U) :
    Continuous (cubeFieldToLp U hU) := by
  have hlip : LipschitzWith 1 (cubeFieldToLp U hU) := by
    apply LipschitzWith.of_dist_le_mul
    intro k l
    simp only [NNReal.coe_one, one_mul]
    have hbound : ∀ᵐ x ∂volumeMeasureOn U,
        ‖extendCubeField U k x - extendCubeField U l x‖ ≤ dist k l := by
      filter_upwards [ae_restrict_mem hU] with x hx
      rw [extendCubeField_apply U k (subset_closure hx), extendCubeField_apply U l (subset_closure hx),
        ← dist_eq_norm]
      exact ContinuousMap.dist_apply_le_dist (f := k) (g := l) (⟨x, subset_closure hx⟩ : closure U)
    rw [dist_eq_norm]
    have he := (memLp_extendCubeField U hU k).toLp_sub (memLp_extendCubeField U hU l)
    calc
      _ = ‖((memLp_extendCubeField U hU k).sub (memLp_extendCubeField U hU l)).toLp
            (extendCubeField U k - extendCubeField U l)‖ := congrArg norm he.symm
      _ = (eLpNormEssSup (extendCubeField U k - extendCubeField U l)
            (volumeMeasureOn U)).toReal := by
        rw [Lp.norm_toLp]
        exact congrArg ENNReal.toReal (eLpNorm_exponent_top
          (((measurable_extendCubeField U k).sub
            (measurable_extendCubeField U l)).aestronglyMeasurable))
      _ ≤ dist k l :=
        (ENNReal.toReal_mono ENNReal.ofReal_ne_top
          (eLpNormEssSup_le_of_ae_bound hbound)).trans_eq (ENNReal.toReal_ofReal dist_nonneg)
  exact hlip.continuous

/-- Measurability of the literal defect for the finite cutoff and an arbitrary
measurable constant skew correction. -/
theorem measurable_cutoffDefect_of_skew_shift [NeZero d] (M : ABKModel d)
    (L m : ℤ) (c : Cutoff.CutoffSample d → Mat d) (hc : Measurable c)
    (hskew : ∀ ω, matTranspose (c ω) = -c ω)
    (A : Cutoff.CutoffSample d → CoeffOn (cubeDomain (originCube d m)))
    (hA : ∀ ω x, x ∈ openCubeSet (originCube d m) →
      (A ω).toCoeffField x = M.nu • (1 : Mat d) + (Cutoff.cutoff L ω x - c ω))
    {s : ℝ} (hs : 0 < s) (sigma : PositiveScalar) :
    (Measurable fun ω => homogenizationErrorAtScale m s (A ω) sigma) ∧
      (Measurable fun ω => homogenizationErrorAtScale22 m s (A ω) sigma) := by
  let Q := originCube d m
  let U := openCubeSet Q
  let : CompactSpace (closure U) := isCompact_iff_compactSpace.1 (cutoff_isCompact_closure_openCubeSet Q)
  let : IsFiniteMeasure (volumeMeasureOn U) :=
    (isOpenBoundedConvexDomain_openCubeSet Q).isFiniteMeasure_restrict_volume
  let hU : MeasurableSet U := measurableSet_openCubeSet Q
  let f (ω : Cutoff.CutoffSample d) : C(closure U, Mat d) :=
    localCutoff U L ω.1 - ContinuousMap.const (closure U) (c ω)
  have hlocal : Measurable (localCutoff U L) :=
    (measurable_localCutoff ⟨cubeCenter Q, cubeCenter_mem_openCubeSet Q⟩ L).mono
      (Shell.restrictionSigma_le_ambient _ _) le_rfl
  have hf : Measurable f := by
    apply ContinuousMap.measurable_iff_eval.2
    intro x
    exact ((continuous_eval_const x).measurable.comp
      (hlocal.comp measurable_subtype_coe)).sub hc
  let k₀ (ω : Cutoff.CutoffSample d) := cubeFieldToLp U hU (f ω)
  have hcoef (ω : Cutoff.CutoffSample d) :
      ∀ᵐ x ∂volumeMeasureOn U, k₀ ω x = Cutoff.cutoff L ω x - c ω := by
    filter_upwards [(memLp_extendCubeField U hU (f ω)).coeFn_toLp, ae_restrict_mem hU]
      with x hx hxU
    change (k₀ ω) x = _ at hx ⊢
    rw [hx, extendCubeField_apply U (f ω) (subset_closure hxU)]
    change localCutoff U L ω.1 ⟨x, subset_closure hxU⟩ - c ω = _
    rw [localCutoff_eq_abk_cutoff]
  have hskewLp (ω : Cutoff.CutoffSample d) :
      ∀ᵐ x ∂volumeMeasureOn U, matTranspose (k₀ ω x) = -k₀ ω x := by
    filter_upwards [hcoef ω] with x hx
    rw [hx]
    change Matrix.transpose _ = _
    rw [Matrix.transpose_sub, Cutoff.cutoff_skew,
      show Matrix.transpose (c ω) = -c ω from hskew ω]
    abel
  let : MeasurableSpace (Lp (Mat d) ∞ (volumeMeasureOn U)) := borel _
  let : BorelSpace (Lp (Mat d) ∞ (volumeMeasureOn U)) := ⟨rfl⟩
  have hk : Measurable k₀ := (continuous_cubeFieldToLp U hU).measurable.comp hf
  let ν : {v : ℝ // 0 < v} := ⟨M.nu, M.nu_pos⟩
  let S (N : ℕ) := {ω : Cutoff.CutoffSample d | ‖k₀ ω‖ ≤ (N : ℝ)}
  have hS (N : ℕ) : MeasurableSet (S N) := hk.norm measurableSet_Iic
  have hcover : ⋃ N, S N = Set.univ := by
    ext ω
    simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    exact exists_nat_ge ‖k₀ ω‖
  let k (N : ℕ) (ω : S N) : CutoffSkewBall Q (N : ℝ) :=
    ⟨k₀ ω.1, ω.2, hskewLp ω.1⟩
  have hmk (N : ℕ) : Measurable (k N) := (hk.comp measurable_subtype_coe).subtype_mk
  let F (N : ℕ) (ω : S N) := cutoffLinfTriadicFamily Q ν (N : ℝ) (k N ω)
  have he (N : ℕ) (ω : S N) : CoeffOn.AEEq ((F N ω).coeffOn Q) (A ω.1) := by
    have hgood := cutoffLinfTriadicFamily_ae_eq_on_descendant Q Q Subset.rfl ν (N : ℝ) (k N ω)
    change _ =ᵐ[volumeMeasureOn U] _
    filter_upwards [hgood, hcoef ω.1, ae_restrict_mem hU] with x h₁ h₂ hx
    exact h₁.trans ((congrArg (fun K : Mat d => M.nu • (1 : Mat d) + K) h₂).trans
      (hA ω.1 x hx).symm)
  have hm (N : ℕ) (p : Homogenization.Book.Ch02.MultiscaleExponent) (hp : p.IsAdmissible) :
      Measurable fun ω : S N => HomogenizationErrorOnCube Q s p (.finite 2) (F N ω)
        (isotropicComparatorMatrix sigma) :=
    (continuous_cutoffLinf_defect Q ν (N : ℝ) hs _ p (.finite 2) hp
      (by norm_num [Homogenization.Book.Ch02.MultiscaleExponent.IsAdmissible])).measurable.comp (hmk N)
  have hmeas (g : Cutoff.CutoffSample d → ℝ)
      (hg : ∀ N : ℕ, Measurable (fun ω : S N => g ω.1)) : Measurable g := by
    intro T hT
    have hex : g ⁻¹' T = ⋃ N : ℕ, Subtype.val '' ((fun ω : S N => g ω.1) ⁻¹' T) := by
      ext ω
      constructor
      · intro hω
        obtain ⟨N, hN⟩ := Set.mem_iUnion.mp (show ω ∈ ⋃ N, S N by rw [hcover]; trivial)
        exact Set.mem_iUnion.mpr ⟨N, ⟨⟨ω, hN⟩, hω, rfl⟩⟩
      · intro hω
        obtain ⟨N, ⟨j, hj, rfl⟩⟩ := Set.mem_iUnion.mp hω
        exact hj
    rw [hex]
    exact MeasurableSet.iUnion fun N =>
      (MeasurableEmbedding.subtype_coe (hS N)).measurableSet_image.mpr (hg N hT)
  constructor
  · apply hmeas
    intro N
    convert hm N .infinity trivial using 1
    funext ω
    exact homogenizationErrorAtScale_characterization m s (A ω.1) sigma (F N ω) (he N ω)
  · apply hmeas
    intro N
    convert hm N (.finite 2) (by norm_num [Homogenization.Book.Ch02.MultiscaleExponent.IsAdmissible])
      using 1
    funext ω
    exact homogenizationErrorAtScale22_characterization m s (A ω.1) sigma (F N ω) (he N ω)

/-- The recentered cutoff defect is measurable at every sample. -/
theorem measurable_literal_fluxCorrectedError [NeZero d] (M : ABKModel d) (L m : ℤ)
    {s : ℝ} (hs : 0 < s) : Measurable (fluxCorrectedError M L m s) := by
  let Q := originCube d m
  have hc : Measurable (fluxIncrementAverage M L m Q) :=
    measurable_pi_iff.2 fun i => measurable_pi_iff.2 fun j =>
      measurable_fluxIncrementAverage_entry M L m Q i j
  have ha (ω : Cutoff.CutoffSample d) (x : Vec d) :
      (fluxCorrectedCoeffOn M L m Q ω).toCoeffField x =
        M.nu • (1 : Mat d) + (Cutoff.cutoff L ω x - fluxIncrementAverage M L m Q ω) := by
    rw [fluxCorrectedCoeffOn_toCoeffField, fluxCorrectedField_apply,
      Cutoff.coefficientCutoff_apply, add_sub_assoc]
  exact (measurable_cutoffDefect_of_skew_shift M L m _ hc
    (fun ω => by ext i j; exact fluxIncrementAverage_skew M L m Q ω i j)
    (fluxCorrectedCoeffOn M L m Q) (fun ω x _ => ha ω x) hs (Annealed.sigmaBar M m)).1

/-- The literal annular defect is measurable at every sample. -/
theorem measurable_literal_annularErrorAtom [NeZero d] (M : ABKModel d) (m : ℤ)
    {s : ℝ} (hs : 0 < s) : Measurable (annularErrorAtom M m s) := by
  exact (measurable_cutoffDefect_of_skew_shift M (m - 2) m (fun _ => 0) measurable_const
    (fun _ => by simp only [matTranspose, Matrix.transpose_zero, neg_zero])
    (fun ω => Cutoff.coefficientCutoffCoeffOn M (m - 2) ω (originCube d m))
    (fun _ _ _ => by rw [sub_zero]; rfl)
    hs (Annealed.sigmaBar M (m - 2))).2

end SpontaneousStochasticity.CutoffRegularity
