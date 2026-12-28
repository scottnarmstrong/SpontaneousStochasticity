module

public import SpontaneousStochasticity.Defect.FieldGauges
public import SpontaneousStochasticity.Defect.MomentConversion
import SpontaneousStochasticity.Defect.CubeObservables
import Homogenization.Book.Ch02.Theorems.MultiscaleEllipticity.Finite.Properties

/-! # Cutoff-scale tile moments and domination of the local blocks -/

public section

namespace SpontaneousStochasticity.Defect

open Homogenization Homogenization.Book.Ch02 Homogenization.IndependentSums MeasureTheory
open CoarseObservables (relativeCoarseEllipticity)
open scoped ENNReal

/-- Each reference-scaled coarse block is nonnegative and at most the
relative ellipticity on its own cube. -/
theorem finiteCutoff_scaled_blocks_le_ellipticity {d : ℕ} [NeZero d] (Q : TriadicCube d)
    (F : TriadicCoeffFamily d) (s₀ : {v : ℝ // 0 < v}) {s : ℝ} (hs : 0 < s) :
    0 ≤ (s₀ : ℝ)⁻¹ * coarseBMatrixNorm Q F ∧
      (s₀ : ℝ)⁻¹ * coarseBMatrixNorm Q F ≤ relativeCoarseEllipticity Q F s s₀ ∧
    0 ≤ (s₀ : ℝ) * coarseSigmaStarInvMatrixNorm Q F ∧
      (s₀ : ℝ) * coarseSigmaStarInvMatrixNorm Q F ≤ relativeCoarseEllipticity Q F s s₀ := by
  have hp := s₀.2.le
  have hi := inv_nonneg.mpr hp
  have hu := mul_nonneg hi (LambdaSq_finite_nonneg Q F hs le_rfl)
  have hl := mul_nonneg hp (inv_nonneg.mpr (lambdaSq_finite_nonneg Q F hs le_rfl))
  exact ⟨mul_nonneg hi (norm_nonneg _),
    (mul_le_mul_of_nonneg_left (oneCube_b_le_LambdaSq_finite Q F hs le_rfl) hi).trans
      (le_add_of_nonneg_right hl),
    mul_nonneg hp (norm_nonneg _),
    (mul_le_mul_of_nonneg_left (oneCube_sigmaStarInv_le_lambdaSq_finite_inv Q F hs le_rfl) hp).trans
      (le_add_of_nonneg_left hu)⟩

private theorem finiteCutoff_integral_le_of_eLpNorm_one {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {X : Ω → ℝ} {a : ℝ} (ha : 0 ≤ a) (hX : ∀ ω, 0 ≤ X ω)
    (h : eLpNorm X 1 μ ≤ ENNReal.ofReal a) : Integrable X μ ∧ ∫ ω, X ω ∂μ ≤ a := by
  have hp : MemLp X 1 μ := h.trans_lt ENNReal.ofReal_lt_top
  refine ⟨memLp_one_iff_integrable.mp hp, ?_⟩
  rw [hp.eLpNorm_eq_integral_rpow_norm one_ne_zero ENNReal.one_ne_top] at h
  simpa only [ENNReal.toReal_one, inv_one, Real.rpow_one, Real.norm_eq_abs,
    funext (fun ω => abs_of_nonneg (hX ω))] using (ENNReal.ofReal_le_ofReal_iff ha).mp h

/-- Cutoff moment growth gives the same tail on every cutoff tile and
controls the means of both locally measurable scaled block norms. -/
theorem finiteCutoff_cutoff_tile_bounds {d : ℕ} [NeZero d] {γ cstar : ℝ}
    {P : ProbabilityMeasure (ShellSequence d)} (hP : ShellLaw d γ cstar P)
    {κ : ShellSequence d → Vec d → Mat d} {ρ : ℝ}
    (hκ : Blocks.IsStationarySkewField P κ ρ) (ν : {v : ℝ // 0 < v})
    (s₀ : {v : ℝ // 0 < v}) (r : ℤ) {A₀ ι : ℝ} (hA : 0 < A₀) (hι : 0 < ι)
    (hm : ∀ p : ℝ, 1 ≤ p →
      eLpNorm (fun ω => relativeCoarseEllipticity (originCube d r)
        (finiteRangeCoeffFamily hκ ν ω) (1 / 64) s₀) (ENNReal.ofReal p) P.toMeasure ≤
          ENNReal.ofReal (A₀ * p ^ ι)) (R : TriadicCube d) (hR : R.scale = r) :
    let F := finiteRangeCoeffFamily hκ ν
    let Z := fun ω => relativeCoarseEllipticity R (F ω) (1 / 64) s₀
    let U := fun ω => (s₀ : ℝ)⁻¹ * coarseBMatrixNorm R (F ω)
    let L := fun ω => (s₀ : ℝ) * coarseSigmaStarInvMatrixNorm R (F ω)
    IsBigO P.toMeasure (gammaSigma (1 / ι)) Z (Real.exp 1 * A₀) ∧
      ∫ ω, Z ω ∂P.toMeasure ≤ A₀ ∧
      IsBigO P.toMeasure (gammaSigma (1 / ι)) U (Real.exp 1 * A₀) ∧
      ∫ ω, U ω ∂P.toMeasure ≤ A₀ ∧
      IsBigO P.toMeasure (gammaSigma (1 / ι)) L (Real.exp 1 * A₀) ∧
      ∫ ω, L ω ∂P.toMeasure ≤ A₀ := by
  intro F Z U L
  have hs : (0 : ℝ) < 1 / 64 := by norm_num
  have hb (ω : ShellSequence d) := finiteCutoff_scaled_blocks_le_ellipticity R (F ω) s₀ hs
  have hZ (ω : ShellSequence d) : 0 ≤ Z ω := (hb ω).1.trans (hb ω).2.1
  have hU (ω : ShellSequence d) : 0 ≤ U ω := (hb ω).1
  have hL (ω : ShellSequence d) : 0 ≤ L ω := (hb ω).2.2.1
  have hUZ (ω : ShellSequence d) : U ω ≤ Z ω := (hb ω).2.1
  have hLZ (ω : ShellSequence d) : L ω ≤ Z ω := (hb ω).2.2.2
  have htile (p : ℝ) (hp : 1 ≤ p) : eLpNorm Z (ENNReal.ofReal p) P.toMeasure ≤
      ENNReal.ofReal (A₀ * p ^ ι) := by
    change eLpNorm (fun ω => relativeCoarseEllipticity R (F ω) (1 / 64) s₀) _ _ ≤ _
    rw [finiteCutoff_ellipticity_eLpNorm_eq_origin hP hκ ν R hs, hR]
    exact hm p hp
  have hΓ := finiteCutoff_gammaSigma_of_eLpNorm_growth hA hι htile
  have h1 : eLpNorm Z 1 P.toMeasure ≤ ENNReal.ofReal A₀ := by
    simpa only [ENNReal.ofReal_one, Real.one_rpow, mul_one] using htile 1 le_rfl
  have hint := finiteCutoff_integral_le_of_eLpNorm_one hA.le hZ h1
  have hnormU : ∀ ω, ‖U ω‖ ≤ ‖Z ω‖ := by
    intro ω
    simpa only [Real.norm_eq_abs, abs_of_nonneg (hU ω), abs_of_nonneg (hZ ω)] using hUZ ω
  have hnormL : ∀ ω, ‖L ω‖ ≤ ‖Z ω‖ := by
    intro ω
    simpa only [Real.norm_eq_abs, abs_of_nonneg (hL ω), abs_of_nonneg (hZ ω)] using hLZ ω
  obtain ⟨B, S, hB, hS, heB, heS⟩ := finiteCutoff_exists_local_coarse_blocks hκ ν R
  have hres : Measurable (fun (ω : ShellSequence d) (x : cubeSet R) => κ ω x.1) :=
    Measurable.of_eval (fun x => (measurable_pi_apply x.1).comp hκ.1)
  have hBU : AEStronglyMeasurable U P.toMeasure :=
    (((hB.mono hres.comap_le le_rfl).const_mul (s₀ : ℝ)⁻¹).aestronglyMeasurable).congr
      (heB.mono (fun _ hw => congrArg (fun x => (s₀ : ℝ)⁻¹ * x) hw.symm))
  have hBS : AEStronglyMeasurable L P.toMeasure :=
    (((hS.mono hres.comap_le le_rfl).const_mul (s₀ : ℝ)).aestronglyMeasurable).congr
      (heS.mono (fun _ hw => congrArg (fun x => (s₀ : ℝ) * x) hw.symm))
  refine ⟨hΓ, hint.2, IsBigO.of_abs_le hΓ ?_, ?_, IsBigO.of_abs_le hΓ ?_, ?_⟩
  · simpa only [Real.norm_eq_abs] using hnormU
  · exact (integral_mono (hint.1.mono' hBU (Filter.Eventually.of_forall fun ω => by
        simpa only [Real.norm_eq_abs, abs_of_nonneg (hZ ω)] using hnormU ω)) hint.1 hUZ).trans hint.2
  · simpa only [Real.norm_eq_abs] using hnormL
  · exact (integral_mono (hint.1.mono' hBS (Filter.Eventually.of_forall fun ω => by
        simpa only [Real.norm_eq_abs, abs_of_nonneg (hZ ω)] using hnormL ω)) hint.1 hLZ).trans hint.2

end SpontaneousStochasticity.Defect
