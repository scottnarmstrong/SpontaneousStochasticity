module

public import SpontaneousStochasticity.TranslationSpectral.CyclicIntertwining
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousFunctions

/-! # The scalar Borel calculus of a Euclidean unitary action

The domain of a symbol at a vector is its L² integrability under the vector's
diagonal coefficient measure. Bounded symbols act linearly, as follows by
testing in a common scalar space that dominates the measures of the vectors
being added.
-/

public section

namespace SpontaneousStochasticity.TranslationSpectral

open MeasureTheory BoundedContinuousFunction Set
open scoped ENNReal ComplexInnerProductSpace

section Restriction

variable {E : Type*} [MeasurableSpace E] {μ ν : Measure E} {C : ℝ≥0∞}

/-- Restriction of scalar L² along a measure domination, as a complex-linear map. -/
noncomputable def shellLpRestrict (hC : C ≠ ∞) (h : μ ≤ C • ν) :
    Lp ℂ 2 ν →L[ℂ] Lp ℂ 2 μ := by
  let L : Lp ℂ 2 ν →L[ℝ] Lp ℂ 2 μ := Lp.LpToLpOfMeasureLeSMul hC h
  refine LinearMap.mkContinuous
    { toFun := L
      map_add' := L.map_add
      map_smul' := fun c g => ?_ } ‖L‖ L.le_opNorm
  apply Lp.ext
  change (L (c • g) : E → ℂ) =ᵐ[μ] (c • L g : Lp ℂ 2 μ)
  filter_upwards [Lp.coeFn_LpToLpOfMeasureLeSMul hC h (c • g),
    Lp.coeFn_LpToLpOfMeasureLeSMul hC h g, Lp.coeFn_smul c (L g),
    (Measure.absolutelyContinuous_of_le_smul h).ae_eq (Lp.coeFn_smul c g)] with x h₁ h₂ h₃ h₄
  change L (c • g) x = (c • g : Lp ℂ 2 ν) x at h₁
  change L g x = g x at h₂
  rw [h₁, h₃, h₄, Pi.smul_apply, Pi.smul_apply, h₂]

theorem ae_shellLpRestrict (hC : C ≠ ∞) (h : μ ≤ C • ν) (g : Lp ℂ 2 ν) :
    (shellLpRestrict hC h g : E → ℂ) =ᵐ[μ] g := by
  unfold shellLpRestrict
  exact Lp.coeFn_LpToLpOfMeasureLeSMul hC h g

theorem shellLpRestrict_toLp (hC : C ≠ ∞) (h : μ ≤ C • ν)
    {m : E → ℂ} (hmν : MemLp m 2 ν) (hmμ : MemLp m 2 μ) :
    shellLpRestrict hC h (hmν.toLp m) = hmμ.toLp m := by
  apply Lp.ext
  exact (ae_shellLpRestrict hC h _).trans
    (((Measure.absolutelyContinuous_of_le_smul h).ae_eq hmν.coeFn_toLp).trans hmμ.coeFn_toLp.symm)

end Restriction

variable {E H : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

variable (U : E → H ≃ₗᵢ[ℂ] H)
  (hzero : ∀ v, U 0 v = v) (hadd : ∀ x y v, U (x + y) v = U x (U y v))
  (hcont : ∀ f, Continuous fun x => U x f)

/-- A scalar spectral symbol acting on a vector in its domain. -/
@[expose] noncomputable def unitarySpectralApply (f : H) (m : E → ℂ) (hm : MemLp m 2 (unitaryCoefficientMeasure U hzero hadd f (hcont f) : Measure E)) : H :=
  unitaryCyclicIsometry U hzero hadd f (hcont f) (hm.toLp m)

/-- The cyclic representation gives the spectral norm identity. -/
theorem norm_sq_unitarySpectralApply (f : H) (m : E → ℂ) (hm : MemLp m 2 (unitaryCoefficientMeasure U hzero hadd f (hcont f) : Measure E)) :
    ‖unitarySpectralApply U hzero hadd hcont f m hm‖ ^ 2 = ∫ ξ, ‖m ξ‖ ^ 2 ∂(unitaryCoefficientMeasure U hzero hadd f (hcont f) : Measure E) := by
  unfold unitarySpectralApply
  rw [LinearIsometry.norm_map]
  apply Complex.ofReal_injective
  have he : (‖hm.toLp m‖ : ℂ) ^ 2 = ⟪hm.toLp m, hm.toLp m⟫ :=
    (inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (hm.toLp m)).symm
  rw [Complex.ofReal_pow, he, L2.inner_def, ← integral_complex_ofReal]
  apply integral_congr_ae
  filter_upwards [hm.coeFn_toLp] with ξ hξ
  rw [hξ, inner_self_eq_norm_sq_to_K, Complex.ofReal_pow]
  rfl

/-- Diagonal matrix element of the spectral calculus. -/
theorem inner_unitarySpectralApply (f : H) (m : E → ℂ) (hm : MemLp m 2 (unitaryCoefficientMeasure U hzero hadd f (hcont f) : Measure E)) :
    ⟪f, unitarySpectralApply U hzero hadd hcont f m hm⟫ = ∫ ξ, m ξ ∂(unitaryCoefficientMeasure U hzero hadd f (hcont f) : Measure E) := by
  have hf : unitaryCyclicIsometry U hzero hadd f (hcont f) (shellCharacterLp (unitaryCoefficientMeasure U hzero hadd f (hcont f) : Measure E) 0) = f := by
    rw [unitaryCyclicIsometry_character, hzero]
  change ⟪f, unitaryCyclicIsometry U hzero hadd f (hcont f) (hm.toLp m)⟫ = _
  calc
    _ = ⟪unitaryCyclicIsometry U hzero hadd f (hcont f) (shellCharacterLp (unitaryCoefficientMeasure U hzero hadd f (hcont f) : Measure E) 0), unitaryCyclicIsometry U hzero hadd f (hcont f) (hm.toLp m)⟫ :=
      congrArg (fun g : H => ⟪g, unitaryCyclicIsometry U hzero hadd f (hcont f) (hm.toLp m)⟫) hf.symm
    _ = _ := by
      rw [LinearIsometry.inner_map_map, L2.inner_def]
      apply integral_congr_ae
      filter_upwards [ae_shellCharacterLp (unitaryCoefficientMeasure U hzero hadd f (hcont f) : Measure E) 0, hm.coeFn_toLp] with ξ h₁ h₂
      rw [h₁, h₂, RCLike.inner_apply', innerProbChar_apply]
      simp

/-- The norm of a bounded symbol on a vector is at most its bound times the input norm. -/
theorem norm_unitarySpectralApply_le (f : H) {m : E → ℂ} {M : ℝ}
    (hM : 0 ≤ M) (hm : MemLp m 2 (unitaryCoefficientMeasure U hzero hadd f (hcont f) : Measure E)) (hbound : ∀ ξ, ‖m ξ‖ ≤ M) :
    ‖unitarySpectralApply U hzero hadd hcont f m hm‖ ≤ M * ‖f‖ := by
  have hi : Integrable (fun ξ => ‖m ξ‖ ^ (2 : ℕ)) (unitaryCoefficientMeasure U hzero hadd f (hcont f) : Measure E) :=
    (memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable).mp hm
  have h := integral_mono hi (integrable_const (M ^ 2)) fun ξ =>
    pow_le_pow_left₀ (norm_nonneg _) (hbound ξ) _
  rw [integral_const, smul_eq_mul, unitaryCoefficientMeasure_real_univ,
    ← norm_sq_unitarySpectralApply U hzero hadd hcont f m hm, mul_comm, ← mul_pow] at h
  exact le_of_pow_le_pow_left₀ two_ne_zero (mul_nonneg hM (norm_nonneg _)) h

/-- Clause (ii) of the translation lemma, with the complex pairing read as its real part. -/
theorem norm_sq_unitarySpectralApply_le_inner (f : H) {m : E → ℝ}
    (hm : MemLp (fun ξ => (m ξ : ℂ)) 2 (unitaryCoefficientMeasure U hzero hadd f (hcont f) : Measure E)) (hnonneg : ∀ ξ, 0 ≤ m ξ)
    (hbound : ∀ ξ, m ξ ≤ 1) :
    ‖unitarySpectralApply U hzero hadd hcont f (fun ξ => (m ξ : ℂ)) hm‖ ^ 2 ≤
      (⟪f, unitarySpectralApply U hzero hadd hcont f (fun ξ => (m ξ : ℂ)) hm⟫ : ℂ).re := by
  rw [norm_sq_unitarySpectralApply, inner_unitarySpectralApply, integral_complex_ofReal,
    Complex.ofReal_re]
  have hi : Integrable (fun ξ => ‖(m ξ : ℂ)‖ ^ (2 : ℕ)) (unitaryCoefficientMeasure U hzero hadd f (hcont f) : Measure E) :=
    (memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable).mp hm
  have hm' : Integrable (fun ξ => (m ξ : ℂ)) (unitaryCoefficientMeasure U hzero hadd f (hcont f) : Measure E) :=
    memLp_one_iff_integrable.mp (hm.mono_exponent one_le_two)
  refine integral_mono hi hm'.re (fun ξ => ?_)
  rw [Complex.norm_real, Real.norm_of_nonneg (hnonneg ξ), pow_two]
  exact mul_le_of_le_one_right (hnonneg ξ) (hbound ξ)

end SpontaneousStochasticity.TranslationSpectral
