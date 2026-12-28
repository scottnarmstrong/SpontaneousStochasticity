module

public import Mathlib.Analysis.Convolution
public import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import Mathlib.MeasureTheory.Group.LIntegral
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal

/-! # The L¹–L² Young inequality from weighted Cauchy–Schwarz and Tonelli -/

public section

namespace SpontaneousStochasticity.Endpoint

open MeasureTheory MeasureTheory.Measure
open scoped ENNReal Convolution

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
  {μ : Measure X} {ν : Measure Y}

private theorem lintegral_mul_sq_le (k f : X → ℝ≥0∞)
    (hk : Measurable k) (hf : Measurable f) :
    (∫⁻ y, k y * f y ∂μ) ^ (2 : ℕ) ≤
      (∫⁻ y, k y ∂μ) * ∫⁻ y, k y * f y ^ (2 : ℕ) ∂μ := by
  let ρ := μ.withDensity k
  have hh := ENNReal.lintegral_mul_norm_pow_le (μ := ρ)
    (f := fun _ => 1) (g := fun y => f y ^ (2 : ℕ)) (by fun_prop)
    (hf.pow_const _).aemeasurable (p := 1 / 2) (q := 1 / 2)
    (by norm_num) (by norm_num) (by norm_num)
  have hc : ∀ a : ℝ≥0∞, (a ^ (2 : ℕ)) ^ (1 / 2 : ℝ) = a := by
    intro a
    rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
    norm_num
  have hsq : ∀ a : ℝ≥0∞, (a ^ (1 / 2 : ℝ)) ^ (2 : ℕ) = a := by
    intro a
    rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
    norm_num
  simp only [ENNReal.one_rpow, hc, one_mul] at hh
  have hpow := pow_le_pow_left' hh 2
  rw [mul_pow, hsq, hsq] at hpow
  simpa only [Pi.mul_apply, ρ, lintegral_withDensity_eq_lintegral_mul _ hk hf,
    lintegral_withDensity_eq_lintegral_mul _ hk measurable_const,
    lintegral_withDensity_eq_lintegral_mul _ hk (hf.pow_const _), mul_one] using hpow

/-- An integral operator with both marginal kernel masses bounded by `K`
has squared L² bound `K²`. This form includes counting measure. -/
theorem lintegral_kernel_sq_le [SFinite μ] [SFinite ν]
    (k : X → Y → ℝ≥0∞) (hk : Measurable (Function.uncurry k))
    (f : Y → ℝ≥0∞) (hf : Measurable f) (K : ℝ≥0∞) (hK : K ≠ ⊤)
    (hrow : ∀ x, (∫⁻ y, k x y ∂ν) ≤ K) (hcol : ∀ y, (∫⁻ x, k x y ∂μ) ≤ K) :
    (∫⁻ x, (∫⁻ y, k x y * f y ∂ν) ^ (2 : ℕ) ∂μ) ≤
      K ^ (2 : ℕ) * ∫⁻ y, f y ^ (2 : ℕ) ∂ν := by
  have hkf : Measurable (Function.uncurry fun x y => k x y * f y ^ (2 : ℕ)) :=
    hk.fun_mul ((hf.comp measurable_snd).pow_const _)
  calc
    _ ≤ ∫⁻ x, K * ∫⁻ y, k x y * f y ^ (2 : ℕ) ∂ν ∂μ :=
      lintegral_mono fun x => (lintegral_mul_sq_le _ f hk.of_uncurry_left hf).trans
        (mul_le_mul_left (hrow x) _)
    _ = K * ∫⁻ y, (∫⁻ x, k x y ∂μ) * f y ^ (2 : ℕ) ∂ν := by
      rw [lintegral_const_mul' _ _ hK, lintegral_lintegral_swap hkf.aemeasurable]
      congr 1
      exact lintegral_congr fun y => lintegral_mul_const _ hk.of_uncurry_right
    _ ≤ K * ∫⁻ y, K * f y ^ (2 : ℕ) ∂ν :=
      mul_le_mul_right (lintegral_mono fun y => mul_le_mul_left (hcol y) _) _
    _ = _ := by
      rw [lintegral_const_mul' _ _ hK, ← mul_assoc, ← sq]

variable {G F : Type*} [AddCommGroup G] [MeasurableSpace G]
  [MeasurableAdd₂ G] [MeasurableNeg G]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Young's L¹–L² convolution estimate, with the squared norms expressed
as nonnegative integrals. -/
theorem lintegral_convolution_enorm_sq_le {m : Measure G} [SFinite m]
    [IsAddRightInvariant m] [IsAddLeftInvariant m] [IsNegInvariant m]
    {a : G → ℝ} {w : G → F} (ha : StronglyMeasurable a) (hw : StronglyMeasurable w)
    (hA : (∫⁻ y, ‖a y‖ₑ ∂m) ≠ ⊤) :
    (∫⁻ x, ‖(a ⋆[ContinuousLinearMap.lsmul ℝ ℝ, m] w) x‖ₑ ^ (2 : ℕ) ∂m) ≤
      (∫⁻ y, ‖a y‖ₑ ∂m) ^ (2 : ℕ) * ∫⁻ y, ‖w y‖ₑ ^ (2 : ℕ) ∂m := by
  let k := fun x y : G => ‖a (x - y)‖ₑ
  have hk : Measurable (Function.uncurry k) := ha.measurable.enorm.comp
    (measurable_fst.sub measurable_snd)
  apply le_trans _ (lintegral_kernel_sq_le k hk (fun y => ‖w y‖ₑ)
    hw.enorm _ hA
    (fun x => (lintegral_sub_left_eq_self (fun y => ‖a y‖ₑ) x).le)
    (fun y => (lintegral_sub_right_eq_self (fun x => ‖a x‖ₑ) y).le))
  apply lintegral_mono
  intro x
  dsimp only
  rw [convolution_lsmul_swap]
  apply pow_le_pow_left' _ 2
  refine (enorm_integral_le_lintegral_enorm _).trans_eq ?_
  exact lintegral_congr fun y => enorm_smul (a (x - y)) (w y)

end SpontaneousStochasticity.Endpoint
