module

public import SpontaneousStochasticity.Interfaces.Gridselect
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! # Time windows for the small-scale path modulus -/

public section

namespace SpontaneousStochasticity.PathModulus

open Interfaces.Gridselect Interfaces.Tight

/-- The time attached to a window, using the discount at the inner scale. -/
@[expose] noncomputable def modulusGridTime (gamma c : ℝ) (m : ℤ) (k : ℕ) : ℝ :=
  (c / 4) * (tightnessDiscount gamma (limitGridInnerScale m k))⁻¹ * (3 : ℝ) ^ k

theorem modulusGridTime_pos {gamma c : ℝ} (hc : 0 < c) (m : ℤ) (k : ℕ) :
    0 < modulusGridTime gamma c m k := by
  unfold modulusGridTime tightnessDiscount
  positivity

theorem modulusGridTime_eq (gamma c : ℝ) (m : ℤ) (k : ℕ) :
    modulusGridTime gamma c m k =
      (c / 4) * (3 : ℝ) ^ ((2 - gamma) * ((m : ℝ) - 1)) *
        (3 : ℝ) ^ (-(1 - gamma) * (k : ℝ)) := by
  have h3 : (0 : ℝ) < 3 := by norm_num
  rw [modulusGridTime, tightnessDiscount, limitGridInnerScale, Int.cast_sub, Int.cast_natCast,
    ← Real.rpow_neg h3.le, ← Real.rpow_natCast, mul_assoc, ← Real.rpow_add h3,
    mul_assoc, ← Real.rpow_add h3]
  congr 2
  ring

theorem modulusGridTime_discount_mul_two (gamma c : ℝ) (m : ℤ) (k : ℕ) :
    tightnessDiscount gamma (limitGridInnerScale m k) *
      (2 * modulusGridTime gamma c m k) = c / 2 * (3 : ℝ) ^ k := by
  have hdiscount : 0 < tightnessDiscount gamma (limitGridInnerScale m k) := by
    unfold tightnessDiscount
    positivity
  unfold modulusGridTime
  field_simp
  ring

end SpontaneousStochasticity.PathModulus
