module

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! # The passage from discrete layers to exponential decay -/

public section

namespace SpontaneousStochasticity.Contain

private theorem containment_sqrt_layer_power (T : ℝ) :
    Real.sqrt ((5 : ℝ)⁻¹ ^ ⌊T / 8⌋₊) ≤
      Real.sqrt 5 * Real.exp (-(T * Real.log 5 / 16)) := by
  let N := ⌊T / 8⌋₊
  have hN : T / 8 - 1 ≤ (N : ℝ) := by
    have h := Nat.lt_floor_add_one (T / 8)
    linarith only [h]
  have hlog : 0 < Real.log 5 := Real.log_pos (by norm_num)
  have heq : (5 : ℝ)⁻¹ ^ N = Real.exp ((N : ℝ) * -Real.log 5) := by
    rw [Real.exp_nat_mul, Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 5)]
  rw [heq, ← Real.exp_half, ← Real.exp_log (by norm_num : (0 : ℝ) < 5),
    ← Real.exp_half, ← Real.exp_add, Real.log_exp]
  apply Real.exp_le_exp.mpr
  have hh := mul_le_mul_of_nonneg_right hN hlog.le
  linarith only [hh]

/-- Enlarge the dimensional constant so the same (C) is the prefactor,
the contrast exponent, and the denominator of the exponential rate. -/
theorem containment_exists_exp_bound (B S : ℝ) (hB : 0 < B) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {K T : ℝ}, 1 ≤ K → 0 ≤ T →
      B * K ^ S * Real.sqrt ((5 : ℝ)⁻¹ ^ ⌊T / 8⌋₊) ≤
        C * K ^ C * Real.exp (-T / C) := by
  let C := max 1 (max S (max (B * Real.sqrt 5) (16 / Real.log 5)))
  have hC : 1 ≤ C := le_max_left _ _
  have hC0 := zero_lt_one.trans_le hC
  have hS : S ≤ C := (le_max_left _ _).trans (le_max_right _ _)
  have hBC : B * Real.sqrt 5 ≤ C :=
    ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
  have hrate : 16 / Real.log 5 ≤ C :=
    ((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
  refine ⟨C, hC, ?_⟩
  intro K T hK hT
  have hlog : 0 < Real.log 5 := Real.log_pos (by norm_num)
  have hrecip : 1 / C ≤ Real.log 5 / 16 := by
    have hh := one_div_le_one_div_of_le (div_pos (by norm_num : (0 : ℝ) < 16) hlog) hrate
    simpa only [one_div, inv_div] using hh
  have he : Real.exp (-(T * Real.log 5 / 16)) ≤ Real.exp (-T / C) := by
    apply Real.exp_le_exp.mpr
    have hh := mul_le_mul_of_nonneg_left hrecip hT
    linarith only [hh, show T * (1 / C) = T / C by ring,
      show T * (Real.log 5 / 16) = T * Real.log 5 / 16 by ring,
      show -T / C = -(T / C) by ring]
  calc
    _ ≤ B * K ^ S * (Real.sqrt 5 * Real.exp (-(T * Real.log 5 / 16))) :=
      mul_le_mul_of_nonneg_left (containment_sqrt_layer_power T) (by positivity)
    _ = (B * Real.sqrt 5) * K ^ S * Real.exp (-(T * Real.log 5 / 16)) := by ring
    _ ≤ _ := mul_le_mul
      (mul_le_mul hBC (Real.rpow_le_rpow_of_exponent_le hK hS) (by positivity) hC0.le)
      he (Real.exp_pos _).le (by positivity)

end SpontaneousStochasticity.Contain
