module

public import SpontaneousStochasticity.PathResults.FreeResponse.Gradient
import SpontaneousStochasticity.PathResults.FreeResponse.Weights
import SpontaneousStochasticity.PathResults.FreeResponse.Kernel

import Homogenization.Sobolev.Fractional.ContinuousInterpolation.UnitCubeGeometry

/-! # Identification of the free response and the pointwise comparison -/

public section

namespace SpontaneousStochasticity.PathResults.FreeResponse

open Homogenization MarkovProcess MeasureTheory Set Gauss Viscous Sharp
open scoped ENNReal NNReal

noncomputable section

variable {d : ℕ} {γ : ℝ}

open Flip

variable {n R l C a s t : ℝ} {χ : Vec d → ℝ}

@[expose] def pref (n R : ℝ) : ℂ := 2 * Complex.I * (n : ℂ) / R

theorem pref_bound (hn : n ∈ ({1, 2} : Set ℝ)) (hR : 1 ≤ R) : ‖pref n R‖ ≤ 4 := by
  rw [pref, mul_div_assoc, ← Complex.ofReal_div, norm_mul, norm_mul, Complex.norm_I,
    mul_one, Complex.norm_real, Real.norm_eq_abs, show ‖(2:ℂ)‖ = 2 by norm_num]
  linarith [freq_bound hn hR]

private theorem phase_eq (i : Fin d) (n R : ℝ) (x y : Vec d) :
    Complex.exp (Complex.I * ↑(n*(y i-x i)/R)) =
      Complex.exp (-Complex.I * ↑(n*x i/R)) * wave i n R y := by
  rw [wave, ← Complex.exp_add]
  congr 1
  push_cast
  ring

/-- The modulation at the starting point subtracts its phase from the
terminal phase. The derivative acts in the velocity direction. -/
theorem free_identity (i : Fin d) (n : ℝ) (hR : 0 < R) (ht : 0 < t)
    (hs : s ∈ Ioo 0 t) (j : ShellSequence d) (y : Vec d) :
    let a := R^2/t
    pref n R * (∫ x, variationKernel i n R t j s y x) =
      2 * (freeHeat (a*s) (initial i n R) y *
        fderiv ℝ (freeHeat (a*(t-s)) (wave i n R)) y (drift j y)) := by
  intro a
  have ha : 0 < a := by unfold a; positivity
  have he : -(a*(t-s)) * (n/R)^2 = -(n^2)*(1-s/t) := by
    unfold a
    field_simp
  rw [free_density (mul_pos ha hs.1), wave_heat i n R (mul_pos ha (sub_pos.mpr hs.2)).le,
    he, fderiv_const_mul ((wave_smooth i n R).differentiable (by simp) y),
    smul_apply, smul_eq_mul, wave_derivative, ← integral_mul_const, ← integral_const_mul,
    ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  dsimp only
  rw [variationKernel, phase_eq, initial, pref, show a*s = s*(R^2/t) by exact mul_comm _ _]
  push_cast
  ring

private theorem product_sub (b c u v : ℂ) :
    ‖2*(b*u) - 2*(c*v)‖ ≤ 2*(‖b-c‖*‖u‖ + ‖c‖*‖u-v‖) := by
  rw [show 2*(b*u) - 2*(c*v) = 2*((b-c)*u+c*(u-v)) by ring, norm_mul, show ‖(2:ℂ)‖ = 2 by norm_num]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  rw [← norm_mul, ← norm_mul]
  exact norm_add_le ..

/-- Uniform coefficient in the pointwise cutoff error. -/
@[expose] def factor (d : ℕ) (C : ℝ) :=
  2*((2*tailFactor d + 2)*(C+2) + (tailFactor d + 1)*(2*(C+2)+2))

theorem factor_pos (d : ℕ) (hC : 0 < C) : 0 < factor d C := by
  have := tailFactor_pos d
  unfold factor
  positivity

private theorem weighted_gradient (heat : dirichletHeatStmt)
    (w : Window d n R l γ C χ) (i : Fin d) (ha : 0 < a) (hs : 0 < s) (hu : a*s ≤ 2*R^2)
    {r : ℝ} (hr : 0 < r) (hr' : a*r ≤ 2*R^2)
    (x : Vec d) (hx : x ∈ openCube 0 l) :
    ‖freeHeat (a*s) (initial i n R) x‖ *
      ‖fderiv ℝ (dirichletHeat 0 l a (forward i n R χ) r) x -
        fderiv ℝ (freeHeat (a*r) (wave i n R)) x‖ ≤
      (tailFactor d + 1)*(2*(C+2)+2)*γ^4 := by
  have hc := w.pos
  have hd := tailFactor_pos d
  by_cases h : ‖x‖ < l/9
  · rw [mul_assoc]
    exact mul_le_mul ((free_bound i n w.rad.1 _ x).trans (by linarith))
      (gradient_error heat w i ha hr hr' x h) (norm_nonneg _) (by positivity)
  have he := (norm_sub_le ..).trans (add_le_add (gradient_bound heat w i ha hr x hx)
    (free_gradient_bound i w.freq w.rad.1 (mul_pos ha hr).le x))
  rw [mul_right_comm]
  exact mul_le_mul (free_outer w i (mul_pos ha hs) hu x h) (he.trans (by linarith))
    (norm_nonneg _) (by positivity)

theorem slice_times (hR : 0 < R) (ht : 0 < t) (hs : s ∈ Ioo 0 t) :
    let a := R^2/t
    0 < a ∧ a*s ≤ 2*R^2 ∧ a*(t-s) ≤ 2*R^2 := by
  intro a
  have ha : 0 < a := by unfold a; positivity
  have he : a*t = R^2 := div_mul_cancel₀ _ ht.ne'
  exact ⟨ha, by linarith [sq_nonneg R, mul_lt_mul_of_pos_left hs.2 ha],
    by linarith [sq_nonneg R, mul_pos ha hs.1]⟩

/-- Pointwise comparison for positive forward and backward times. -/
theorem pointwise (heat : dirichletHeatStmt)
    (w : Window d n R l γ C χ) (i : Fin d) (ht : 0 < t) (hs : s ∈ Ioo 0 t)
    (j : ShellSequence d) (x : Vec d) (hx : x ∈ openCube 0 l)
    (hv : euclideanNorm (drift j x) ≤ C * Real.sqrt (gaussianLogScale γ)) :
    let B := killedVariation j l (R^2/t) t (forward i n R χ) (backward i n R χ)
    ‖2 * B s x - pref n R * (∫ y, variationKernel i n R t j s x y)‖ ≤
      factor d C * γ^4 * (C * Real.sqrt (gaussianLogScale γ)) := by
  intro B
  obtain ⟨ha,hu,hr⟩ := slice_times w.hR ht hs
  have hc := w.pos
  have hd := tailFactor_pos d
  have h1 := backward_error heat w i ha hs.1 hu x hx
  have h2 := gradient_bound heat w i ha (sub_pos.mpr hs.2) x hx
  have h3 := weighted_gradient heat w i ha hs.1 hu (sub_pos.mpr hs.2) hr x hx
  have hv' := (norm_le_euclideanNorm _).trans hv
  rw [free_identity i n w.hR ht hs]
  dsimp only [B, killedVariation]
  apply (product_sub ..).trans
  rw [← sub_apply]
  apply le_trans (b := 2 * (((2*tailFactor d+2)*γ^4) * ((C+2)*‖drift j x‖) +
    ((tailFactor d + 1)*(2*(C+2)+2)*γ^4)*‖drift j x‖))
  · apply mul_le_mul_of_nonneg_left _ (by norm_num)
    apply add_le_add
    · exact mul_le_mul h1 ((ContinuousLinearMap.le_opNorm _ _).trans
        (mul_le_mul_of_nonneg_right h2 (norm_nonneg _))) (norm_nonneg _) (by positivity)
    · apply (mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)).trans
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right h3 (norm_nonneg _)
  · apply le_trans _ (mul_le_mul_of_nonneg_left hv'
      (mul_nonneg (factor_pos d hc).le (by positivity)))
    unfold factor
    exact le_of_eq (by ring)

end

end SpontaneousStochasticity.PathResults.FreeResponse
