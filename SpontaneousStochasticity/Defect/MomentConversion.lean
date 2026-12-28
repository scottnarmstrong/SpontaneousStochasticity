module

public import Homogenization.Book.Ch04.Theorems.Concentration
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! # Conversion of cutoff moment growth to the stretched-exponential gauge -/

public section

namespace SpontaneousStochasticity.Defect

open Homogenization.IndependentSums MeasureTheory
open scoped ENNReal

/-- All-order (L^p) growth in the fixed-cutoff class gives an absolute
stretched-exponential tail with index (1/iota). -/
theorem finiteCutoff_gammaSigma_of_eLpNorm_growth {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X : Ω → ℝ}
    {A ι : ℝ} (hA : 0 < A) (hι : 0 < ι)
    (h : ∀ p : ℝ, 1 ≤ p → eLpNorm X (ENNReal.ofReal p) μ ≤ ENNReal.ofReal (A * p ^ ι)) :
    IsBigO μ (gammaSigma (1 / ι)) X (Real.exp 1 * A) := by
  refine isBigO_gammaSigma_of_moment_growth (one_div_pos.mpr hι) hA ?_
  intro p hp
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have hpn : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp0).ne'
  have hf : MemLp X (ENNReal.ofReal p) μ :=
    (h p hp).trans_lt ENNReal.ofReal_lt_top
  have hI : Integrable (fun ω => |X ω| ^ p) μ := by
    simpa only [ENNReal.toReal_ofReal hp0.le, Real.norm_eq_abs] using
      hf.integrable_norm_rpow hpn ENNReal.ofReal_ne_top
  refine ⟨hI, ?_⟩
  have hnorm := h p hp
  rw [hf.eLpNorm_eq_integral_rpow_norm hpn ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal hp0.le] at hnorm
  have hB : 0 ≤ A * p ^ ι := mul_nonneg hA.le (Real.rpow_nonneg hp0.le _)
  have he := (ENNReal.ofReal_le_ofReal_iff hB).mp hnorm
  simp only [Real.norm_eq_abs] at he
  let I := ∫ ω, |X ω| ^ p ∂μ
  have hI0 : 0 ≤ I := integral_nonneg (fun _ => Real.rpow_nonneg (abs_nonneg _) _)
  have hpow := Real.rpow_le_rpow (Real.rpow_nonneg hI0 p⁻¹) he hp0.le
  change (I ^ p⁻¹) ^ p ≤ _ at hpow
  rw [← Real.rpow_mul hI0, inv_mul_cancel₀ hp0.ne', Real.rpow_one] at hpow
  simpa only [one_div, inv_inv] using hpow

end SpontaneousStochasticity.Defect
