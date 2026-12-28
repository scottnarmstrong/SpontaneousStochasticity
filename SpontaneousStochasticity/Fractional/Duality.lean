module

public import Mathlib.Analysis.Distribution.Sobolev
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.Fourier.FourierTransform

/-! # The negative Sobolev norm as a norm on Schwartz test functionals -/

public section

namespace SpontaneousStochasticity.Fractional

open MeasureTheory FourierTransform TemperedDistribution
open scoped ENNReal SchwartzMap ComplexInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

local notation "L²" => Lp (α := E) ℂ 2 volume
local notation "W" => fun (s : ℝ) (x : E) => Complex.ofReal ((1 + ‖x‖ ^ 2) ^ (s / 2))
local notation "B" => SchwartzMap.fourierMultiplierCLM ℂ

private theorem sobolev_test_cancel (s : ℝ) (φ : 𝓢(E, ℂ)) :
    B (W s) (B (W (-s)) φ) = φ := by
  rw [SchwartzMap.fourierMultiplierCLM_fourierMultiplierCLM_apply (by fun_prop) (by fun_prop)]
  have hw : W (-s) * W s = fun _ : E => (1 : ℂ) := by
    funext x
    change Complex.ofReal _ * Complex.ofReal _ = 1
    rw [← Complex.ofReal_mul, ← Real.rpow_add (by positivity),
      show -s / 2 + s / 2 = 0 by ring, Real.rpow_zero, Complex.ofReal_one]
  rw [mul_comm (W s) (W (-s)), hw, SchwartzMap.fourierMultiplierCLM_const, one_smul]
  rfl

private theorem besselPotential_eval (s : ℝ) (D : 𝓢'(E, ℂ)) (φ : 𝓢(E, ℂ)) :
    besselPotential E ℂ s D φ = D (B (W s) φ) := by
  rw [besselPotential, TemperedDistribution.fourierMultiplierCLM_apply_apply,
    SchwartzMap.fourierMultiplierCLM_apply]
  congr 1
  let g := SchwartzMap.smulLeftCLM ℂ (W s) (𝓕 φ)
  let f := SchwartzMap.smulLeftCLM ℂ (W s) (𝓕⁻ φ)
  have hgrow : (W s).HasTemperateGrowth := by fun_prop
  have hf : (f : E → ℂ) = g ∘ LinearIsometryEquiv.neg ℝ := by
    funext x
    change f x = g (-x)
    dsimp [f, g]
    rw [SchwartzMap.smulLeftCLM_apply_apply hgrow, SchwartzMap.smulLeftCLM_apply_apply hgrow,
      SchwartzMap.fourierInv_coe, SchwartzMap.fourier_coe, Real.fourierInv_eq_fourier_neg]
    simp only [norm_neg]
  change 𝓕 f = 𝓕⁻ g
  ext x
  rw [SchwartzMap.fourier_coe, SchwartzMap.fourierInv_coe, hf,
    Real.fourier_comp_linearIsometry, Real.fourierInv_eq_fourier_neg]
  rfl

private theorem lp_tempered_test_eq_inner (v : L²) (φ : 𝓢(E, ℂ)) :
    Lp.toTemperedDistribution v φ =
      ⟪Complex.conjCLE.toContinuousLinearMap.compLp v, φ.toLp 2 volume⟫ := by
  rw [Lp.toTemperedDistribution_apply, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [Complex.conjCLE.toContinuousLinearMap.coeFn_compLp v,
    φ.coeFn_toLp 2 volume] with x hx hφ
  rw [hx, hφ]
  simp [RCLike.inner_apply, smul_eq_mul, mul_comm]

private theorem conj_compLp_norm (v : L²) :
    ‖Complex.conjCLE.toContinuousLinearMap.compLp v‖ = ‖v‖ := by
  simp only [Lp.norm_def]
  congr 1
  refine eLpNorm_congr_norm_ae (Lp.aestronglyMeasurable _) (Lp.aestronglyMeasurable _) ?_
  filter_upwards [Complex.conjCLE.toContinuousLinearMap.coeFn_compLp v] with x hx
  rw [hx]
  exact Complex.conjLIE.norm_map (v x)

private theorem conj_compLp_involutive (v : L²) :
    Complex.conjCLE.toContinuousLinearMap.compLp
      (Complex.conjCLE.toContinuousLinearMap.compLp v) = v := by
  apply Lp.ext
  filter_upwards [Complex.conjCLE.toContinuousLinearMap.coeFn_compLp v,
    Complex.conjCLE.toContinuousLinearMap.coeFn_compLp
      (Complex.conjCLE.toContinuousLinearMap.compLp v)] with x hx hx'
  rw [hx', hx]
  exact Complex.conj_conj (v x)

private theorem lp_representation_iff_test_bound (D : 𝓢'(E, ℂ)) {C : ℝ} (hC : 0 ≤ C) :
    (∃ v : L², D = Lp.toTemperedDistribution v ∧ ‖v‖ ≤ C) ↔
      ∀ φ : 𝓢(E, ℂ), ‖D φ‖ ≤ C * ‖φ.toLp 2 volume‖ := by
  constructor
  · rintro ⟨v, rfl, hv⟩ φ
    rw [lp_tempered_test_eq_inner]
    exact (norm_inner_le_norm _ _).trans (by
      rw [conj_compLp_norm]
      exact mul_le_mul_of_nonneg_right hv (norm_nonneg _))
  · intro h
    let j := (SchwartzMap.toLpCLM ℂ ℂ 2 (volume : Measure E)).toLinearMap
    have hj : DenseRange j :=
      SchwartzMap.denseRange_toLpCLM (p := 2) ENNReal.ofNat_ne_top
    let T := D.toLinearMap.extendOfNorm j
    have hT : ‖T‖ ≤ C := LinearMap.opNorm_extendOfNorm_le hj hC h
    let u : L² := (InnerProductSpace.toDual ℂ L²).symm T
    let v : L² := Complex.conjCLE.toContinuousLinearMap.compLp u
    refine ⟨v, ?_, ?_⟩
    · ext φ
      rw [lp_tempered_test_eq_inner, conj_compLp_involutive]
      exact (LinearMap.extendOfNorm_eq hj ⟨C, h⟩ φ).symm.trans
        (InnerProductSpace.toDual_symm_apply (x := j φ) (y := T)).symm
    · rw [conj_compLp_norm, show ‖u‖ = ‖T‖ from (InnerProductSpace.toDual ℂ L²).symm.norm_map T]
      exact hT

/-- The negative-order Bessel norm is the exact dual bound on Schwartz
tests with the positive-order Bessel norm. A functional satisfying the
test bound has an L² Bessel representative with the same bound. -/
theorem exists_negative_bessel_norm_le_iff_test_bound (s : ℝ) (D : 𝓢'(E, ℂ))
    {C : ℝ} (hC : 0 ≤ C) :
    (∃ v : L², besselPotential E ℂ (-s) D = Lp.toTemperedDistribution v ∧ ‖v‖ ≤ C) ↔
      ∀ φ : 𝓢(E, ℂ), ‖D φ‖ ≤ C *
        ‖((SchwartzMap.fourierMultiplierCLM ℂ
          (fun x : E => Complex.ofReal ((1 + ‖x‖ ^ 2) ^ (s / 2))) φ).toLp 2 volume)‖ := by
  rw [lp_representation_iff_test_bound _ hC]
  constructor
  · intro h φ
    have ht := h (B (W s) φ)
    have hcancel : B (W (-s)) (B (W s) φ) = φ := by
      simpa only [neg_neg] using sobolev_test_cancel (-s) φ
    rw [besselPotential_eval, hcancel] at ht
    exact ht
  · intro h φ
    have ht := h (B (W (-s)) φ)
    rw [sobolev_test_cancel] at ht
    simpa only [besselPotential_eval] using ht

end SpontaneousStochasticity.Fractional
