module

public import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Function.L2Space

/-! # The squared pair-difference integral and mean subtraction -/

public section

namespace SpontaneousStochasticity.Cellpair

open MeasureTheory
open scoped ENNReal

/-- Under a probability measure the squared difference of two independent
samples integrates to twice the squared deviation from the mean. -/
theorem cellpair_integral_sq_difference {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsProbabilityMeasure μ] {f : α → ℝ} (hf : MemLp f 2 μ) :
    (∫ p : α × α, (f p.2 - f p.1) ^ 2 ∂(μ.prod μ)) =
      2 * ∫ x, (f x - ∫ y, f y ∂μ) ^ 2 ∂μ := by
  let m := ∫ x, f x ∂μ
  have h1 := hf.integrable (by norm_num)
  have h2 := hf.integrable_sq
  have hF := hf.comp_measurePreserving (measurePreserving_fst (μ := μ) (ν := μ))
  have hG := hf.comp_measurePreserving (measurePreserving_snd (μ := μ) (ν := μ))
  have hcross : Integrable (fun p : α × α => f p.1 * f p.2) (μ.prod μ) :=
    hF.integrable_mul hG
  have hprod :
      (∫ p : α × α, (f p.2 - f p.1) ^ 2 ∂(μ.prod μ)) =
        (∫ x, f x ^ 2 ∂μ) - 2 * m ^ 2 + (∫ x, f x ^ 2 ∂μ) := by
    have hexp (p : α × α) : (f p.2 - f p.1) ^ 2 =
        f p.2 ^ 2 - 2 * (f p.1 * f p.2) + f p.1 ^ 2 := by ring
    simp_rw [hexp]
    rw [integral_add (f := fun p : α × α => f p.2 ^ 2 - 2 * (f p.1 * f p.2))
      (g := fun p : α × α => f p.1 ^ 2) (hG.integrable_sq.sub (hcross.const_mul 2))
      hF.integrable_sq, integral_sub (f := fun p : α × α => f p.2 ^ 2)
      (g := fun p : α × α => 2 * (f p.1 * f p.2)) hG.integrable_sq (hcross.const_mul 2),
      integral_const_mul, integral_prod_mul]
    have hfst : (∫ p : α × α, f p.1 ^ 2 ∂(μ.prod μ)) = ∫ x, f x ^ 2 ∂μ := by
      simpa only [mul_one, integral_const, probReal_univ, one_smul] using
        (integral_prod_mul (μ := μ) (ν := μ) (fun x => f x ^ 2) (fun _ => (1 : ℝ)))
    have hsnd : (∫ p : α × α, f p.2 ^ 2 ∂(μ.prod μ)) = ∫ x, f x ^ 2 ∂μ := by
      simpa only [one_mul, integral_const, probReal_univ, one_smul] using
        (integral_prod_mul (μ := μ) (ν := μ) (fun _ => (1 : ℝ)) (fun x => f x ^ 2))
    rw [hfst, hsnd]
    simp only [m, pow_two]
  have hmean :
      (∫ x, (f x - m) ^ 2 ∂μ) = (∫ x, f x ^ 2 ∂μ) - m ^ 2 := by
    have hexp (x : α) : (f x - m) ^ 2 = f x ^ 2 - (2 * m) * f x + m ^ 2 := by ring
    simp_rw [hexp]
    rw [integral_add (f := fun x => f x ^ 2 - (2 * m) * f x)
      (h2.sub (h1.const_mul _)) (integrable_const _),
      integral_sub (g := fun x => (2 * m) * f x) h2 (h1.const_mul _),
      integral_const_mul, integral_const, probReal_univ, one_smul]
    change _ - (2 * m) * m + m ^ 2 = _
    ring
  rw [hprod, hmean]
  ring

/-- Nonnegative integral form of the same identity. -/
theorem cellpair_lintegral_sq_difference {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsProbabilityMeasure μ] {f : α → ℝ} (hf : MemLp f 2 μ) :
    (∫⁻ p : α × α, ENNReal.ofReal ((f p.2 - f p.1) ^ 2) ∂(μ.prod μ)) =
      2 * ENNReal.ofReal (∫ x, (f x - ∫ y, f y ∂μ) ^ 2 ∂μ) := by
  have hF := hf.comp_measurePreserving (measurePreserving_fst (μ := μ) (ν := μ))
  have hG := hf.comp_measurePreserving (measurePreserving_snd (μ := μ) (ν := μ))
  rw [← ofReal_integral_eq_lintegral_ofReal
    (f := fun p : α × α => (f p.2 - f p.1) ^ 2) (hG.sub hF).integrable_sq
    (Filter.Eventually.of_forall fun _ => sq_nonneg _), cellpair_integral_sq_difference μ hf,
    ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2), ENNReal.ofReal_ofNat]

end SpontaneousStochasticity.Cellpair
