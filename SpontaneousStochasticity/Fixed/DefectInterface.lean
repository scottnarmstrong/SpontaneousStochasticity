module

public import SpontaneousStochasticity.Interfaces.Defect
import SpontaneousStochasticity.Deductions.Defect.Decay
import SpontaneousStochasticity.Defect.ClassTranspose
import SpontaneousStochasticity.Grad.AnnealedAdjoint

/-! # The finite-range defect theorem at shared interface parameters -/

public section

namespace SpontaneousStochasticity.Fixed

open Homogenization MeasureTheory Grad Filter
open scoped ENNReal Topology

/-- The geometric defect envelope eventually lies below any positive threshold. -/
theorem fixed_defect_threshold (α C δ : ℝ) (hα : 0 < α) (hδ : 0 < δ) :
    ∃ k : ℕ, ∀ n : ℕ, k ≤ n → C * (3 : ℝ) ^ (-α * (n : ℝ)) ≤ δ := by
  let q := (3 : ℝ) ^ (-α)
  have hq₀ : 0 ≤ q := Real.rpow_nonneg (by norm_num) _
  have hq₁ : q < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (neg_lt_zero.mpr hα)
  have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one hq₀ hq₁).const_mul C
  have he (n : ℕ) : q ^ n = (3 : ℝ) ^ (-α * (n : ℝ)) := by
    rw [← Real.rpow_natCast, Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3)]
  simp only [he, mul_zero] at ht
  exact eventually_atTop.1 ((ht.eventually_lt_const hδ).mono fun n hn => hn.le)

end SpontaneousStochasticity.Fixed
