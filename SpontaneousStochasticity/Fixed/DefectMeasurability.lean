module

public import SpontaneousStochasticity.Defect.Class
public import Homogenization.Book.Ch02.HomogenizationError
import SpontaneousStochasticity.Cellprob.CoefficientMeasurable
import SpontaneousStochasticity.CoarseObservables.DefectContinuity
import SpontaneousStochasticity.CoarseObservables.Annealed
import Homogenization.Book.Ch02.Theorems.HomogenizationError.AEEq
import Homogenization.Book.Ch02.Theorems.HomogenizationError.Translation

/-! # Pointwise measurability of the finite-cutoff defect on shell samples -/

public section

namespace SpontaneousStochasticity.Fixed

open Homogenization Homogenization.Book.Ch02 MeasureTheory Grad CoarseObservables
open scoped ENNReal Matrix.Norms.Elementwise

/-- The order-two error only depends on the coefficient on the open root
cube, since all descendant tests use restrictions of that field. -/
theorem fixed_defect_eq_of_agree_on_root {d : ℕ} [NeZero d] (Q : TriadicCube d)
    (a b : TriadicCoeffFamily d) (s : ℝ) (s₀ : Mat d)
    (he : ∀ R, openCubeSet R ⊆ openCubeSet Q → CoeffOn.AEEq (a.coeffOn R) (b.coeffOn R)) :
    HomogenizationErrorOnCube Q s .infinity (.finite 2) a s₀ =
      HomogenizationErrorOnCube Q s .infinity (.finite 2) b s₀ := by
  have hQ (R : TriadicCube d) : translateCube (0 : Fin d → ℤ) R = R := by
    cases R
    simp [translateCube]
  have hshift (n : ℕ) : descendantTranslationShift n (0 : Fin d → ℤ) = 0 := by
    ext i
    simp [descendantTranslationShift]
  have h := HomogenizationErrorOnCube_translateCube_of_normalizedBlockResponseMax
    a b 0 Q s .infinity (.finite 2) s₀ (fun n R hR => by
      rw [hshift, hQ]
      have hR' := openCubeSet_subset_of_mem_descendantsAtScale
        (sub_le_self Q.scale (Int.natCast_nonneg n)) hR
      unfold Book.Ch02.normalizedBlockResponseMax Book.Ch02.normalizedBlockResponseValueSet
      simp only [doubledResponseJ_eq_ofAEEq (he R hR')])
  rwa [hQ] at h

/-- The order-two error is measurable on the shell σ-algebra. The
restriction to the closed root cube is first taken in the continuous-map
topology, and then passed to the a.e. skew subspace of L∞ on the open cube. -/
theorem measurable_fixed_finiteRange_defect {d : ℕ} [NeZero d]
    {P : ProbabilityMeasure (ShellSequence d)} {κ : ShellSequence d → Vec d → Mat d} {ρ : ℝ}
    (hκ : Blocks.IsStationarySkewField P κ ρ) (ν : {v : ℝ // 0 < v})
    (Q : TriadicCube d) {s : ℝ} (hs : 0 < s) (s₀ : ℝ) :
    Measurable (fun ω => HomogenizationErrorOnCube Q s .infinity (.finite 2)
      (Defect.finiteRangeCoeffFamily hκ ν ω) (scalarMatrix s₀)) := by
  let : SecondCountableTopology (Mat d) :=
    inferInstanceAs (SecondCountableTopology (Fin d → Fin d → ℝ))
  let U := openCubeSet Q
  let : CompactSpace (closure U) := isCompact_iff_compactSpace.1
    (cutoff_isCompact_closure_openCubeSet Q)
  let : IsFiniteMeasure (volumeMeasureOn U) :=
    (isBoundedDomain_openCubeSet Q).isFiniteMeasure_restrict_volume
  let : MeasurableSpace (Lp (Mat d) ∞ (volumeMeasureOn U)) := borel _
  let : BorelSpace (Lp (Mat d) ∞ (volumeMeasureOn U)) := ⟨rfl⟩
  let k (ω : ShellSequence d) : C(closure U, Mat d) :=
    ⟨fun x => κ ω x, (hκ.2.1 ω).comp continuous_subtype_val⟩
  have hk : Measurable k := ContinuousMap.measurable_iff_eval.2
    (fun x => (measurable_pi_apply x.1).comp hκ.1)
  let f (ω : ShellSequence d) := Cellprob.cellLpFromCompact Q (k ω)
  have hf : Measurable f := (Cellprob.cellLpFromCompact Q).continuous.measurable.comp hk
  have hfe (ω : ShellSequence d) :
      f ω =ᵐ[volumeMeasureOn U] κ ω :=
    Cellprob.cellLpFromCompact_ae_eq_on Q (k ω) (κ ω) (fun _ => rfl)
  have hskew (ω : ShellSequence d) :
      ∀ᵐ x ∂volumeMeasureOn U, matTranspose (f ω x) = -f ω x := by
    filter_upwards [hfe ω] with x hx
    rw [hx]
    exact hκ.2.2.1 ω x
  let Y (ω : ShellSequence d) := HomogenizationErrorOnCube Q s .infinity (.finite 2)
    (Defect.finiteRangeCoeffFamily hκ ν ω) (scalarMatrix s₀)
  let D (N : ℕ) := {ω : ShellSequence d | ‖f ω‖ ≤ (N : ℝ)}
  have hD (N : ℕ) : MeasurableSet (D N) :=
    measurableSet_le hf.norm measurable_const
  have hm (N : ℕ) : Measurable (fun ω : D N => Y ω.1) := by
    let F (ω : D N) : CutoffSkewBall Q N := ⟨f ω.1, ω.2, hskew ω.1⟩
    have hF : Measurable F := (hf.comp measurable_subtype_coe).codRestrict _
    have hcont := continuous_cutoffLinf_defect Q ν N hs (scalarMatrix s₀)
      .infinity (.finite 2) (by trivial) (by norm_num [MultiscaleExponent.IsAdmissible])
    have h := hcont.measurable.comp hF
    convert h using 1
    funext ω
    apply fixed_defect_eq_of_agree_on_root
    intro R hR
    have hr := cutoffLinfTriadicFamily_ae_eq_on_descendant Q R hR ν N (F ω)
    filter_upwards [hr, (hfe ω.1).filter_mono (ae_mono (Measure.restrict_mono hR le_rfl))]
      with x hx hxe
    rw [hx]
    change ν.1 • (1 : Mat d) + κ ω.1 x = ν.1 • (1 : Mat d) + f ω.1 x
    rw [hxe]
  intro S hS
  have he : Y ⁻¹' S = ⋃ N, Subtype.val '' ((fun ω : D N => Y ω.1) ⁻¹' S) := by
    ext ω
    constructor
    · intro hω
      obtain ⟨N, hN⟩ := exists_nat_ge ‖f ω‖
      exact Set.mem_iUnion.mpr ⟨N, ⟨⟨ω, hN⟩, hω, rfl⟩⟩
    · intro hω
      obtain ⟨N, v, hv, rfl⟩ := Set.mem_iUnion.mp hω
      exact hv
  change MeasurableSet (Y ⁻¹' S)
  rw [he]
  exact MeasurableSet.iUnion fun N =>
    (MeasurableEmbedding.subtype_coe (hD N)).measurableSet_image.mpr (hm N hS)

end SpontaneousStochasticity.Fixed
