module

public import SpontaneousStochasticity.Deductions.Signal.Fourier
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! # The Gaussian-weighted lower bound in Proposition 2.12 -/

public section

namespace SpontaneousStochasticity.Deductions.Signal

open Homogenization MeasureTheory Set

noncomputable section

private theorem cosh_difference (x : ℝ) :
    6*x^2 ≤ Real.cosh (4*x) - Real.cosh (2*x) := by
  let f (n : ℕ) := (4*x)^(2*n) / (Nat.factorial (2*n) : ℝ) -
    (2*x)^(2*n) / (Nat.factorial (2*n) : ℝ)
  have hf : HasSum f (Real.cosh (4*x) - Real.cosh (2*x)) :=
    (Real.hasSum_cosh (4*x)).sub (Real.hasSum_cosh (2*x))
  have hnonneg (n : ℕ) : 0 ≤ f n := by
    unfold f
    rw [← sub_div]
    refine div_nonneg (sub_nonneg.mpr ?_) (Nat.cast_nonneg _)
    rw [pow_mul, pow_mul]
    exact pow_le_pow_left₀ (sq_nonneg _) (by nlinarith [sq_nonneg x]) n
  have h := hf.summable.le_tsum 1 fun n _ => hnonneg n
  rw [hf.tsum_eq] at h
  convert h using 1
  norm_num [f]; ring

private theorem slice_lower {d : ℕ} (i : Fin d) (ξ : HilbertVec d)
    {R t s : ℝ} (hR : R ∈ Ico (1 : ℝ) 3) (ht : 0 < t) (hs : s ∈ Ioc 0 t) :
    (6 * (R/t)^2 * (ξ i)^2 * Real.exp (-18 * ‖ξ‖^2)) * s^2 ≤
      Real.exp (-(R^2) * ‖ξ‖^2) * Real.exp (-(s*(R^2/t)) * ‖ξ‖^2) *
        (Real.cosh (4 * (s*(R^2/t)) * ξ i / R) -
          Real.cosh (2 * (s*(R^2/t)) * ξ i / R)) := by
  have hRp : 0 < R := zero_lt_one.trans_le hR.1
  have hRsq : R^2 ≤ 9 := by nlinarith [hR.2, mul_pos hRp (sub_pos.mpr hR.2)]
  have hs' : s * (R^2/t) ≤ R^2 := by
    rw [mul_div_left_comm]
    exact mul_le_of_le_one_right (sq_nonneg _) ((div_le_one ht).mpr hs.2)
  have hexp : Real.exp (-18 * ‖ξ‖^2) ≤
      Real.exp (-(R^2) * ‖ξ‖^2) * Real.exp (-(s*(R^2/t)) * ‖ξ‖^2) := by
    rw [← Real.exp_add, ← add_mul, Real.exp_le_exp]
    exact mul_le_mul_of_nonneg_right (by linarith only [hRsq, hs']) (sq_nonneg _)
  have hco := cosh_difference ((s*(R^2/t)) * ξ i / R)
  rw [show 4 * (s*(R^2/t) * ξ i / R) = 4 * (s*(R^2/t)) * ξ i / R by ring,
      show 2 * (s*(R^2/t) * ξ i / R) = 2 * (s*(R^2/t)) * ξ i / R by ring] at hco
  calc
    _ = Real.exp (-18 * ‖ξ‖^2) * (6 * ((s*(R^2/t)) * ξ i / R)^2) := by
      field_simp [hRp.ne', ht.ne']
    _ ≤ _ := mul_le_mul hexp hco (by positivity) (by positivity)

/-- The multiplier controls the Gaussian-weighted directional square at every frequency. -/
theorem symbol_lower {d : ℕ} (i : Fin d) (ξ : HilbertVec d) {R t : ℝ}
    (hR : R ∈ Ico (1 : ℝ) 3) (ht : 0 < t) :
    2*t * ((ξ i)^2 * Real.exp (-18 * ‖ξ‖^2)) ≤ symbol i R t ξ := by
  let b := (ξ i)^2 * Real.exp (-18 * ‖ξ‖^2)
  let A := 6 * (R/t)^2 * (ξ i)^2 * Real.exp (-18 * ‖ξ‖^2)
  have hpoly : Continuous (fun s : ℝ => A*s^2) := by fun_prop
  have hfun : Continuous (fun s : ℝ =>
      Real.exp (-(R^2) * ‖ξ‖^2) * Real.exp (-(s*(R^2/t)) * ‖ξ‖^2) *
      (Real.cosh (4 * (s*(R^2/t)) * ξ i / R) -
        Real.cosh (2 * (s*(R^2/t)) * ξ i / R))) := by fun_prop
  have h := setIntegral_mono_on (μ := volume)
    (hpoly.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
    (hfun.integrableOn_Icc.mono_set Ioc_subset_Icc_self) measurableSet_Ioc
    (fun s hs => slice_lower i ξ hR ht hs)
  have hInt : (∫ s in Ioc 0 t, s^2) = t^3/3 := by
    rw [← intervalIntegral.integral_of_le ht.le, integral_pow]
    norm_num
  have hr : 1 ≤ R^2 := by nlinarith [hR.1, sq_nonneg (R-1)]
  refine le_trans ?_ h
  rw [integral_const_mul, hInt]
  calc
    _ ≤ 2*t * b * R^2 := le_mul_of_one_le_right (by dsimp [b]; positivity) hr
    _ = _ := by dsimp [A, b]; field_simp [ht.ne']; ring

end

end SpontaneousStochasticity.Deductions.Signal
