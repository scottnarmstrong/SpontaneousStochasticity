module

public import SpontaneousStochasticity.Deductions.Interfaces

/-! # Linearization of the signed two-frequency statistic -/

@[expose] public section

namespace SpontaneousStochasticity.Deductions.Deviation

open Homogenization MarkovProcess MeasureTheory Set Gauss Viscous Sharp Sharp.Flip PathResults
open scoped ENNReal NNReal ComplexConjugate

noncomputable section

variable {d : ℕ} {γ cstar : ℝ}

def cubic (a b : ℂ) : ℝ := (b * (conj a)^2).im

def linear (a b : ℂ) : ℝ := Real.exp (-2) * b.im - 2 * Real.exp (-5) * a.im

/-- The quadratic remainder in Step 2 of Proposition 2.12. -/
theorem remainder (a b : ℂ) (hb : ‖b‖ ≤ 1) :
    |cubic a b - linear a b| ≤
      3 * (‖a - (Real.exp (-1) : ℂ)‖ ^ 2 + ‖b - (Real.exp (-4) : ℂ)‖ ^ 2) := by
  let u := Real.exp (-1)
  let v := Real.exp (-4)
  have hu : u ≤ 1 := Real.exp_le_one_iff.mpr (by norm_num)
  have h : cubic a b - linear a b =
      (b * (conj (a - (u : ℂ)))^2 + 2 * (u : ℂ) * (b - (v : ℂ)) * conj (a - (u : ℂ))).im := by
    have e : Real.exp (-2) = u*u := by unfold u; rw [← Real.exp_add]; norm_num
    have f : Real.exp (-5) = u*v := by unfold u v; rw [← Real.exp_add]; norm_num
    simp [cubic, linear, e, f, pow_two]
    ring
  rw [h]
  refine (Complex.abs_im_le_norm _).trans ((norm_add_le _ _).trans ?_)
  simp only [norm_mul, norm_pow, Complex.norm_conj, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (show 0 < u from Real.exp_pos _), Complex.norm_ofNat]
  have h₁ := mul_le_mul_of_nonneg_right hb (sq_nonneg ‖a - (u : ℂ)‖)
  have h₂ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hu (by norm_num : (0:ℝ) ≤ 2)) (norm_nonneg (b - (v : ℂ))))
    (norm_nonneg (a - (u : ℂ)))
  nlinarith [sq_nonneg (‖a - (u : ℂ)‖ - ‖b - (v : ℂ)‖)]

end
end SpontaneousStochasticity.Deductions.Deviation
