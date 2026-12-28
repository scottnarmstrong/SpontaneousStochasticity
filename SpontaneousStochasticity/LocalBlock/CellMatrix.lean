module

public import SpontaneousStochasticity.LocalBlock.DirichletGradient
public import SpontaneousStochasticity.LocalBlock.BadAverage
import SpontaneousStochasticity.LocalBlock.WeightedGradientPairing
import SpontaneousStochasticity.Classical.CubeGeometry
import SpontaneousStochasticity.CoarseObservables.CutoffAgreement
import SpontaneousStochasticity.Blocks.CutoffMoments
import SpontaneousStochasticity.CoarseObservables.LocalCutoffProperties

/-! # Raw lower-shell cell matrices on translated parent windows -/

public section

namespace SpontaneousStochasticity.LocalBlock

open MeasureTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section4.Support
open CoarseObservables Interfaces.Dirmean Pairing
open scoped ENNReal InnerProductSpace

private noncomputable def localBlock_cellSkew {d : ℕ} (m : ℤ) (r : ℝ) (hr : 0 < r)
    (ω : ShellSequence d) : PairingSkewField (openCube (0 : Vec d) r) :=
  let Q := openCube (0 : Vec d) r
  letI : CompactSpace (closure Q) := isCompact_iff_compactSpace.1
    (by rw [Classical.closure_openCube_eq_supClosedBall _ hr]; exact isCompact_closedBall _ _)
  ⟨localCutoff Q m ω, localCutoff_skew Q m ω⟩

private theorem localBlock_cellSkew_measurable {d : ℕ} (m : ℤ) (r : ℝ) (hr : 0 < r) :
    @Measurable _ _ (Shell.lowerSigma m (openCube (0 : Vec d) r)) _
      (localBlock_cellSkew (d := d) m r hr) := by
  let Q := openCube (0 : Vec d) r
  let : CompactSpace (closure Q) := isCompact_iff_compactSpace.1
    (by rw [Classical.closure_openCube_eq_supClosedBall _ hr]; exact isCompact_closedBall _ _)
  have hQ : (0 : Vec d) ∈ Q := by
    rw [show Q = openCube (0 : Vec d) r from rfl, Classical.openCube_eq_supBall _ hr]
    exact Metric.mem_ball_self (half_pos hr)
  exact (measurable_localCutoff ⟨0, hQ⟩ m).subtype_mk
    (p := fun k : C(closure Q, Mat d) => ∀ x, matTranspose (k x) = -k x)
    (h := localCutoff_skew Q m)

private theorem localBlock_bump_norm_le {d : ℕ} {j : ℤ} {C : ℝ} {ψ : Vec d → ℝ}
    (hψ : isDirichletCellBump j C ψ) (x : Vec d) : ‖ψ x‖ ≤ max C 0 := by
  rw [Real.norm_eq_abs]
  have h := (le_iSup (fun x => ENNReal.ofReal |ψ x|) x).trans
    ((le_add_right le_rfl).trans hψ.2.2.2.2.2)
  simpa only [ENNReal.toReal_ofReal (abs_nonneg _), ENNReal.toReal_ofReal'] using
    ENNReal.toReal_mono ENNReal.ofReal_ne_top h

private theorem localBlock_adjoint_continuous {d : ℕ} {Q : Set (Vec d)} :
    Continuous (pairingAdjoint (U := Q)) :=
  continuous_subtype_val.neg.subtype_mk _

/-- The cell matrix at the origin on the full sample carrier. The integral is
taken on the parent, with a weight supported in the smaller cell, and
normalized by the smaller cell volume. -/
noncomputable def localBlock_cellMatrix {d : ℕ} [NeZero d] (m k : ℤ)
    (ν σ : {v : ℝ // 0 < v}) (C : ℝ) (ψ : Vec d → ℝ)
    (hψ : isDirichletCellBump (m + k) C ψ)
    (ω : ShellSequence d) : Mat d :=
  let r := (3 : ℝ) ^ (m + k + 2)
  let a := (3 : ℝ) ^ (m + k)
  let Q := openCube (0 : Vec d) r
  let U := openCube (0 : Vec d) a
  let κ := localBlock_cellSkew m r (by dsimp [r]; positivity) ω
  let S := localBlock_weightedGradient (Q := Q) ψ (max C 0)
    hψ.1.continuous.aestronglyMeasurable
    (Filter.Eventually.of_forall (localBlock_bump_norm_le hψ))
  let G := fun (κ : PairingSkewField Q) (e : Vec d) => localBlock_affineGradient 0 r ν κ e (by dsimp [r]; positivity)
  fun i j => (ν.1 / σ.1) * (volume U).toReal⁻¹ *
    ⟪S (G κ (basisVec i)), G (pairingAdjoint κ) (basisVec j)⟫_ℝ

/-- The matrix on the full carrier is measurable in the raw sigma
algebra of the child window. No completion or restriction to OmegaReg
is needed here. -/
theorem localBlock_cellMatrix_measurable {d : ℕ} [NeZero d] (m k : ℤ)
    (ν σ : {v : ℝ // 0 < v}) (C : ℝ) (ψ : Vec d → ℝ)
    (hψ : isDirichletCellBump (m + k) C ψ) :
    @Measurable _ _ (Shell.lowerSigma m (openCube (0 : Vec d) ((3 : ℝ) ^ (m + k + 2)))) _
      (localBlock_cellMatrix m k ν σ C ψ hψ) := by
  let r := (3 : ℝ) ^ (m + k + 2)
  let Q := openCube (0 : Vec d) r
  let : MeasurableSpace (ShellSequence d) := Shell.lowerSigma m Q
  have hr : 0 < r := by dsimp [r]; positivity
  let S := localBlock_weightedGradient (Q := Q) ψ (max C 0)
    hψ.1.continuous.aestronglyMeasurable
    (Filter.Eventually.of_forall (localBlock_bump_norm_le hψ))
  let G := fun (κ : PairingSkewField Q) (e : Vec d) => localBlock_affineGradient 0 r ν κ e hr
  have hG (e : Vec d) : Continuous (G · e) :=
    localBlock_affineGradient_continuous 0 r ν e hr
  refine Measurable.of_eval fun i => Measurable.of_eval fun j => ?_
  have hK := localBlock_cellSkew_measurable (d := d) m r hr
  let t := ν.1 / σ.1 * (volume (openCube (0 : Vec d) ((3 : ℝ) ^ (m + k)))).toReal⁻¹
  have hI : Continuous (fun κ : PairingSkewField Q =>
      t * ⟪S (G κ (basisVec i)), G (pairingAdjoint κ) (basisVec j)⟫_ℝ) :=
    continuous_const.mul
      ((S.continuous.comp (hG (basisVec i))).inner
        ((hG (basisVec j)).comp localBlock_adjoint_continuous))
  exact hI.measurable.comp hK

/-- Truncating by a raw local good event preserves locality, and
translation places the matrix in the corresponding translated window. -/
theorem localBlock_cellMatrix_indicator_translate_measurable {d : ℕ} [NeZero d] (m k : ℤ)
    (ν σ : {v : ℝ // 0 < v}) (C : ℝ) (ψ : Vec d → ℝ)
    (hψ : isDirichletCellBump (m + k) C ψ) (z : Vec d)
    (E : Set (ShellSequence d)) :
    let r := (3 : ℝ) ^ (m + k + 2)
    @MeasurableSet _ (Shell.lowerSigma m (openCube (0 : Vec d) r)) E →
    @Measurable _ _ (Shell.lowerSigma m (openCube z r)) _
      ((E.indicator (localBlock_cellMatrix m k ν σ C ψ hψ)) ∘ ShellField.translateSequence z) := by
  intro r hE
  have hMe := (localBlock_cellMatrix_measurable m k ν σ C ψ hψ).indicator hE
  have hT := localBlock_translate_lowerSigma m (openCube (0 : Vec d) r) z
  rw [localCutoff_translate_openCube, zero_add] at hT
  exact hMe.comp hT

/-- On the regularity event the raw matrix reads the actual stationary cutoff
and the two affine-trace potentials. This identifies its entries with the
untruncated matrix consumed by the mean and uniform Hölder estimates. -/
theorem localBlock_cellMatrix_agree {d : ℕ} [NeZero d] {gamma : ℝ} (hγ : 0 < gamma)
    (m k : ℤ) (ν σ : {v : ℝ // 0 < v}) (C : ℝ) (ψ : Vec d → ℝ)
    (hψ : isDirichletCellBump (m + k) C ψ) (ω : OmegaReg d gamma) :
    let Q := openCube (0 : Vec d) ((3 : ℝ) ^ (m + k + 2))
    let U := openCube (0 : Vec d) ((3 : ℝ) ^ (m + k))
    let A := fun x => ν.1 • (1 : Mat d) + Blocks.retainedShellSum m ∅ ∅ ω.1 x
    ∃ u v : Fin d → H1Function Q,
      (∀ i, isDirichletCellPotential Q A (basisVec i) (u i)) ∧
      (∀ j, isDirichletCellPotential Q (fun x => (A x).transpose) (basisVec j) (v j)) ∧
      ∀ i j, localBlock_cellMatrix m k ν σ C ψ hψ ω.1 i j =
        (ν.1 / σ.1) * volumeAverage U
          (fun x => ψ x * vecDot ((u i).grad x) ((v j).grad x)) := by
  intro Q U A
  let r := (3 : ℝ) ^ (m + k + 2)
  have hr : 0 < r := by dsimp [r]; positivity
  let κ := localBlock_cellSkew m r hr ω.1
  let : CompactSpace (closure Q) := isCompact_iff_compactSpace.1
    (by dsimp only [Q]; rw [Classical.closure_openCube_eq_supClosedBall _ hr]; exact isCompact_closedBall _ _)
  have hQm : MeasurableSet Q := (Resolvent.killed_openCube_domain (0 : Vec d) r).isOpen.measurableSet
  have hUm : MeasurableSet U :=
    (Resolvent.killed_openCube_domain (0 : Vec d) ((3 : ℝ) ^ (m + k))).isOpen.measurableSet
  have hU₀ : 0 < (3 : ℝ) ^ (m + k) := by positivity
  have hUQ : U ⊆ Q := by
    dsimp only [U, Q]
    rw [Classical.openCube_eq_supBall _ hU₀, Classical.openCube_eq_supBall _ hr]
    exact Metric.ball_subset_ball
      (div_le_div_of_nonneg_right (zpow_le_zpow_right₀ (by norm_num) (by omega)) (by norm_num))
  have hsupp : tsupport ψ ⊆ U := by
    intro x hx
    apply Set.mem_pi.2
    intro i hi
    have hh := Set.mem_pi.1 (hψ.2.2.1 hx) i hi
    change 0 - (2 / 3 * (3 : ℝ) ^ (m + k)) / 2 < x i ∧
      x i < 0 + (2 / 3 * (3 : ℝ) ^ (m + k)) / 2 at hh
    change 0 - (3 : ℝ) ^ (m + k) / 2 < x i ∧ x i < 0 + (3 : ℝ) ^ (m + k) / 2
    exact ⟨by linarith only [hh.1, hU₀], by linarith only [hh.2, hU₀]⟩
  have hc (x : Vec d) (hx : x ∈ Q) :
      pairingSkewExtension κ x = Blocks.retainedShellSum m ∅ ∅ ω.1 x := by
    rw [pairingSkewExtension, dite_eq_left (subset_closure hx),
      Blocks.retainedShellSum_eq_abk_cutoff hγ ω]
    exact localCutoff_eq_abk_cutoff Q m (Gauge.cutoffSampleOfOmegaReg hγ ω)
      ⟨x, subset_closure hx⟩
  have hct (x : Vec d) (hx : x ∈ Q) :
      ν.1 • (1 : Mat d) + pairingSkewExtension (pairingAdjoint κ) x = (A x).transpose := by
    have hneg : pairingSkewExtension (pairingAdjoint κ) x = -pairingSkewExtension κ x := by
      have hx' : x ∈ closure (openCube (0 : Vec d) r) := subset_closure hx
      simp only [pairingSkewExtension, dite_eq_left hx', pairingAdjoint,
        ContinuousMap.neg_apply]
    rw [hneg, hc x hx]
    dsimp only [A]
    rw [Matrix.transpose_add, Matrix.transpose_smul, Matrix.transpose_one,
      Blocks.retainedShellSum_skew]
  choose u hu hgu using fun i : Fin d =>
    localBlock_affineGradient_has_lift 0 r ν κ (basisVec i) hr
  choose v hv hgv using fun j : Fin d =>
    localBlock_affineGradient_has_lift 0 r ν (pairingAdjoint κ) (basisVec j) hr
  refine ⟨u, v, ?_, ?_, ?_⟩
  · intro i
    refine ⟨(hu i).1, fun t => ?_⟩
    refine (integral_congr_ae ?_).trans ((hu i).2 t)
    filter_upwards [ae_restrict_mem hQm] with x hx
    dsimp only [A]
    rw [hc x hx]
  · intro j
    refine ⟨(hv j).1, fun t => ?_⟩
    refine (integral_congr_ae ?_).trans ((hv j).2 t)
    filter_upwards [ae_restrict_mem hQm] with x hx
    rw [hct x hx]
  · intro i j
    let S := localBlock_weightedGradient (Q := Q) ψ (max C 0)
      hψ.1.continuous.aestronglyMeasurable
      (Filter.Eventually.of_forall (localBlock_bump_norm_le hψ))
    change (ν.1 / σ.1) * (volume U).toReal⁻¹ *
      ⟪S (localBlock_affineGradient 0 r ν κ (basisVec i) hr),
        localBlock_affineGradient 0 r ν (pairingAdjoint κ) (basisVec j) hr⟫_ℝ = _
    rw [← hgu i, ← hgv j, localBlock_inner_weightedGradient]
    let f := fun x => ψ x * vecDot ((u i).grad x) ((v j).grad x)
    have hF : U.indicator f = f := by
      funext x
      by_cases hx : x ∈ U
      · simp only [Set.indicator_of_mem hx]
      · have hz : ψ x = 0 := by
          by_contra hn
          exact hx (hsupp (subset_tsupport _ hn))
        simp [Set.indicator_of_notMem hx, f, hz]
    have he : (∫ x in Q, f x) = ∫ x in U, f x := by
      rw [← hF, integral_indicator hUm, Measure.restrict_restrict hUm, Set.inter_eq_left.mpr hUQ]
      simp only [hF]
    change (ν.1 / σ.1) * (volume U).toReal⁻¹ * (∫ x in Q, f x) =
      (ν.1 / σ.1) * volumeAverage U f
    rw [he, volumeAverage]
    ring

end SpontaneousStochasticity.LocalBlock
