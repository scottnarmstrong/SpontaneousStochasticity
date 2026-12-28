module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Function.L2Space

/-! # Integrating the pointwise linear response bound -/

public section

namespace SpontaneousStochasticity.Grad

open MeasureTheory Filter
open scoped ENNReal

private theorem memLp_sqrt_of_integrable_nonneg {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {f : X → ℝ} (hi : Integrable f μ) (hn : 0 ≤ᵐ[μ] f) :
    MemLp (fun x => Real.sqrt (f x)) 2 μ := by
  apply (memLp_two_iff_integrable_sq_norm
    (Real.continuous_sqrt.comp_aestronglyMeasurable hi.aestronglyMeasurable)).2
  exact hi.congr (hn.mono fun x hx => by
    change f x = ‖Real.sqrt (f x)‖ ^ 2
    rw [Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt hx])

theorem abs_integral_le_sqrt_integral_mul_sqrt_integral {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {f a b : X → ℝ} (hf : Integrable f μ) (ha : Integrable a μ) (hb : Integrable b μ)
    (han : 0 ≤ᵐ[μ] a) (hbn : 0 ≤ᵐ[μ] b)
    (h : ∀ᵐ x ∂μ, |f x| ≤ Real.sqrt (a x) * Real.sqrt (b x)) :
    |∫ x, f x ∂μ| ≤ Real.sqrt (∫ x, a x ∂μ) * Real.sqrt (∫ x, b x ∂μ) := by
  let A (x : X) := Real.sqrt (a x)
  let B (x : X) := Real.sqrt (b x)
  have hA := memLp_sqrt_of_integrable_nonneg ha han
  have hB := memLp_sqrt_of_integrable_nonneg hb hbn
  let : ENNReal.HolderTriple 2 2 1 := inferInstance
  have hAB : Integrable (fun x => A x * B x) μ := memLp_one_iff_integrable.mp (hA.mul hB)
  have hAp : MemLp A (ENNReal.ofReal 2) μ := by simpa only [ENNReal.ofReal_ofNat] using hA
  have hBp : MemLp B (ENNReal.ofReal 2) μ := by simpa only [ENNReal.ofReal_ofNat] using hB
  have hAeq : (∫ x, A x ^ (2 : ℝ) ∂μ) = ∫ x, a x ∂μ := by
    apply integral_congr_ae
    refine han.mono fun x hx => ?_
    change Real.sqrt (a x) ^ (2 : ℝ) = a x
    rw [Real.rpow_two, Real.sq_sqrt hx]
  have hBeq : (∫ x, B x ^ (2 : ℝ) ∂μ) = ∫ x, b x ∂μ := by
    apply integral_congr_ae
    refine hbn.mono fun x hx => ?_
    change Real.sqrt (b x) ^ (2 : ℝ) = b x
    rw [Real.rpow_two, Real.sq_sqrt hx]
  have hCS := integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
    (Eventually.of_forall fun x => Real.sqrt_nonneg (a x))
    (Eventually.of_forall fun x => Real.sqrt_nonneg (b x)) hAp hBp
  rw [hAeq, hBeq, ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow] at hCS
  calc
    _ ≤ ∫ x, |f x| ∂μ := by simpa only [← Real.norm_eq_abs] using norm_integral_le_integral_norm f
    _ ≤ ∫ x, A x * B x ∂μ := integral_mono_ae hf.abs hAB h
    _ ≤ _ := hCS

end SpontaneousStochasticity.Grad
