module

public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic

/-! # Moment bounds for sums and products of nonnegative observables -/

public section

namespace SpontaneousStochasticity.Cellprob

open MeasureTheory
open scoped ENNReal

/-- A sum of two nonnegative observables has a moment bounded by the sum of
their moments, with the factor `2^p`. -/
theorem cellprob_lintegral_add_rpow_le {α : Type*} [MeasurableSpace α] {mu : Measure α}
    {f g : α → ℝ≥0∞} (hf : AEMeasurable f mu) (hg : AEMeasurable g mu)
    {p : ℝ} (hp : 0 ≤ p) :
    (∫⁻ x, (f x + g x) ^ p ∂mu) ≤
      (2 : ℝ≥0∞) ^ p * ((∫⁻ x, f x ^ p ∂mu) + ∫⁻ x, g x ^ p ∂mu) := by
  calc
    _ ≤ ∫⁻ x, (2 : ℝ≥0∞) ^ p * (f x ^ p + g x ^ p) ∂mu :=
      lintegral_mono fun x => ENNReal.add_rpow_le_two_rpow_mul_rpow_add_rpow _ _ hp
    _ = _ := by
      let F x := f x ^ p
      let G x := g x ^ p
      change (∫⁻ x, (2 : ℝ≥0∞) ^ p * (F + G) x ∂mu) =
        (2 : ℝ≥0∞) ^ p * ((∫⁻ x, F x ∂mu) + ∫⁻ x, G x ∂mu)
      have hF : AEMeasurable F mu := hf.pow_const p
      have hG : AEMeasurable G mu := hg.pow_const p
      rw [lintegral_const_mul'' _ (hF.add hG)]
      simp only [Pi.add_apply, lintegral_add_left' hF]

/-- Higher moments control lower ones on probability spaces, with an
additive one for values below one. -/
theorem cellprob_lintegral_rpow_le_add_higher {α : Type*} [MeasurableSpace α]
    {mu : Measure α} [IsProbabilityMeasure mu] {f : α → ℝ≥0∞} {p q : ℝ}
    (hp : 0 ≤ p) (hpq : p ≤ q) :
    (∫⁻ x, f x ^ p ∂mu) ≤ 1 + ∫⁻ x, f x ^ q ∂mu := by
  calc
    _ ≤ ∫⁻ x, 1 + f x ^ q ∂mu := lintegral_mono fun x => by
      by_cases h : f x ≤ 1
      · have hb := ENNReal.rpow_le_rpow h hp
        rw [ENNReal.one_rpow] at hb
        exact hb.trans le_self_add
      · exact (ENNReal.rpow_le_rpow_of_exponent_le (le_of_not_ge h) hpq).trans le_add_self
    _ = _ := by rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one]

/-- Cauchy–Schwarz in the moment of a product. -/
theorem cellprob_lintegral_mul_rpow_le {α : Type*} [MeasurableSpace α]
    {mu : Measure α} {f g : α → ℝ≥0∞} (hf : AEMeasurable f mu) (hg : AEMeasurable g mu)
    {p : ℝ} (hp : 0 ≤ p) :
    (∫⁻ x, (f x * g x) ^ p ∂mu) ≤
      (∫⁻ x, f x ^ (2 * p) ∂mu) ^ (1 / 2 : ℝ) *
        (∫⁻ x, g x ^ (2 * p) ∂mu) ^ (1 / 2 : ℝ) := by
  have hc : Real.HolderConjugate 2 2 := Real.HolderConjugate.two_two
  simp_rw [ENNReal.mul_rpow_of_nonneg _ _ hp]
  have h := ENNReal.lintegral_mul_le_Lp_mul_Lq mu hc (hf.pow_const p) (hg.pow_const p)
  simpa only [Pi.mul_apply, ← ENNReal.rpow_mul, mul_comm p 2, one_div] using h

end SpontaneousStochasticity.Cellprob
