module

public import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! # The integrable power in the viscosity rate -/

public section

namespace SpontaneousStochasticity.Bilinear

open MeasureTheory Set
open scoped ENNReal Interval

/-- The integrability and evaluation used after Tonelli. -/
theorem bilinear_power_integral {κ ν : ℝ} (hκ : 0 < κ) (hν : 0 < ν) :
    IntegrableOn (fun t : ℝ => t ^ (κ - 1)) (Ioc 0 ν) ∧
      (∫ t in Ioc 0 ν, t ^ (κ - 1)) = κ⁻¹ * ν ^ κ := by
  have hexp : -1 < κ - 1 := by linarith only [hκ]
  have hi : IntervalIntegrable (fun t : ℝ => t ^ (κ - 1)) volume 0 ν :=
    intervalIntegral.intervalIntegrable_rpow' hexp
  refine ⟨(intervalIntegrable_iff_integrableOn_Ioc_of_le hν.le).mp hi, ?_⟩
  rw [← intervalIntegral.integral_of_le hν.le, integral_rpow (Or.inl hexp),
    sub_add_cancel, Real.zero_rpow hκ.ne', sub_zero, div_eq_inv_mul]

/-- Integrating the nonnegative majorant on (μ, ν] is bounded by the
finite integral on (0, ν]. -/
theorem bilinear_power_lintegral_le {κ μ ν A : ℝ} (hκ : 0 < κ)
    (hμ : 0 ≤ μ) (hν : 0 < ν) (hA : 0 ≤ A) :
    (∫⁻ t in Ioc μ ν, ENNReal.ofReal (A * t ^ (κ - 1))) ≤
      ENNReal.ofReal (A * (κ⁻¹ * ν ^ κ)) := by
  have hsub : Ioc μ ν ⊆ Ioc 0 ν := fun _ h => ⟨hμ.trans_lt h.1, h.2⟩
  refine (lintegral_mono' (Measure.restrict_mono hsub le_rfl) le_rfl).trans_eq ?_
  obtain ⟨hi, hpow⟩ := bilinear_power_integral hκ hν
  have hpos : 0 ≤ᵐ[volume.restrict (Ioc 0 ν)] (fun t => A * t ^ (κ - 1)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    exact mul_nonneg hA (Real.rpow_nonneg ht.1.le _)
  rw [← ofReal_integral_eq_lintegral_ofReal (hi.const_mul A) hpos, integral_const_mul, hpow]

end SpontaneousStochasticity.Bilinear
