module

public import SpontaneousStochasticity.PathResults.FreeResponse.Gradient
import SpontaneousStochasticity.PathResults.FreeResponse.Tiles
import SpontaneousStochasticity.PathResults.FreeResponse.Data
import SpontaneousStochasticity.Sharp.Flip.HeatEnvelope
import Mathlib.MeasureTheory.Group.Integral

/-! # Free and reflected evolutions of the modulated density -/

public section

namespace SpontaneousStochasticity.PathResults.FreeResponse

open Homogenization MarkovProcess MeasureTheory Set Gauss Viscous Sharp
open scoped ENNReal NNReal

noncomputable section

variable {d : ℕ} {γ : ℝ}

open Flip Spectrum

variable {n R l C a s u : ℝ} {χ : Vec d → ℝ}

theorem free_integrable (i : Fin d) (n : ℝ) (hR : 1 ≤ R) (u : ℝ) (x : Vec d) :
    Integrable (fun z => initial i n R (x+z)) (heatLaw d u.toNNReal) :=
  Integrable.of_bound ((cont_initial i n R).continuous.comp
    (continuous_const.add continuous_id)).aestronglyMeasurable 1
      (ae_of_all _ (fun _ => (norm_initial ..).le.trans (density_le_one hR _)))

theorem free_bound (i : Fin d) (n : ℝ) (hR : 1 ≤ R) (u : ℝ) (x : Vec d) :
    ‖freeHeat u (initial i n R) x‖ ≤ 1 := by
  unfold freeHeat
  apply (norm_integral_le_of_norm_le_const (C := 1) (ae_of_all _ fun z =>
    (norm_initial ..).le.trans (density_le_one hR _))).trans
  simp

private theorem backward_bound (i : Fin d) (n R : ℝ) (hb : ∀ x, χ x ∈ Icc (0 : ℝ) 1)
    (x : Vec d) : ‖backward i n R χ x‖ ≤ density (R^2) x := by
  rw [backward, norm_mul, neg_mul, ← mul_neg, ← Complex.ofReal_neg, norm_phase,
    mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg
      (mul_nonneg (hb x).1 (density_nonneg ..))]
  exact mul_le_of_le_one_left (density_nonneg ..) (hb x).2

theorem free_outer (w : Window d n R l γ C χ) (i : Fin d)
    (hu : 0 < u) (hu' : u ≤ 2*R^2) (x : Vec d) (hx : ¬ ‖x‖ < l/9) :
    ‖freeHeat u (initial i n R) x‖ ≤ (tailFactor d + 1)*γ^4 := by
  have hl := w.hl
  have := tailFactor_pos d
  apply (split_heat w.tail hl hu hu' (show 0 ≤ tailFactor d * γ^4 by positivity)
    zero_le_one (free_integrable i n w.rad.1 u x) _
    (fun z => (norm_initial ..).le.trans (density_le_one w.rad.1 _))).trans_eq
  · ring
  intro z hz
  rw [norm_initial]
  apply density_small w.rad hl w.tail
  rw [cube_iff (by positivity)] at hz ⊢
  have ht := norm_sub_le (x+z) z
  rw [add_sub_cancel_right] at ht
  linarith

/-- On small displacements the two initial values agree within the inner
ninth. Outside it the wider Gaussian tail bounds both of them. -/
theorem backward_error (heat : dirichletHeatStmt)
    (w : Window d n R l γ C χ) (i : Fin d) (ha : 0 < a) (hs : 0 < s) (hu : a*s ≤ 2*R^2)
    (x : Vec d) (hx : x ∈ openCube 0 l) :
    ‖dirichletHeat 0 l a (backward i n R χ) s x - freeHeat (a*s) (initial i n R) x‖ ≤
      (2*tailFactor d + 2)*γ^4 := by
  have hi := (heat d w.dim 0 l a w.hl ha _ (backward_smooth i n R w.smooth)).2.1 s hs.le x
  have hj := free_integrable i n w.rad.1 (a*s) x
  have hl := w.hl
  have := tailFactor_pos d
  unfold dirichletHeat freeHeat
  rw [← integral_sub hi hj]
  apply (split_heat w.tail hl (mul_pos ha hs) hu (show 0 ≤ 2*tailFactor d * γ^4 by positivity)
    (show (0:ℝ) ≤ 2 by norm_num) (hi.sub hj) _ _).trans_eq
  · ring
  · intro z hz
    rw [Pi.sub_apply]
    by_cases h : x+z ∈ openCube 0 (l/9)
    · rw [cube_iff (by positivity)] at h
      rw [odd_inside hl _ ((cube_iff hl _).2 (by linarith)), backward, initial,
        w.core _ ((cube_iff (by positivity) _).2 (by linarith)), one_mul, sub_self, norm_zero]
      positivity
    · have hsmall := density_small w.rad hl w.tail
      have hb : ∀ y ∉ openCube 0 (l/9), ‖backward i n R χ y‖ ≤ tailFactor d * γ^4 :=
        fun y hy => (backward_bound i n R w.range y).trans (hsmall y hy)
      rw [cube_iff (by positivity)] at hz
      rw [cube_iff hl] at hx
      have h' : ‖x+z‖ < l/2 + l/18 := by linarith [norm_add_le x z]
      apply (norm_sub_le ..).trans
      rw [norm_initial, mul_assoc, two_mul]
      exact add_le_add (odd_outer hl hb _ h h') (hsmall _ h)
  · intro z
    rw [Pi.sub_apply]
    apply (norm_sub_le ..).trans
    rw [norm_initial]
    exact (add_le_add (odd_bound hl (fun y =>
      (backward_bound i n R w.range y).trans (density_le_one w.rad.1 y)) _)
      (density_le_one w.rad.1 _)).trans (by norm_num)

/-- A positive-time free heat average written with initial position
as the integration variable. -/
theorem free_density (hu : 0 < u) (g : Wave d) (y : Vec d) :
    freeHeat u g y = ∫ x, (density u (y-x) : ℂ) * g x := by
  rw [freeHeat, heatLaw, gaussian_product_density _ hu]
  change (∫ z, g (y+z) ∂(volume : Measure (Vec d)).withDensity
    (fun z => ((density u z).toNNReal : ℝ≥0∞))) = _
  rw [integral_withDensity_eq_integral_smul (density_measurable u).real_toNNReal,
    ← integral_add_right_eq_self (μ := volume)
      (f := fun x => (density u (y-x) : ℂ) * g x) y]
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  have he : density u (y-(z+y)) = density u z := by
    rw [show y-(z+y) = -z by abel, density_eq u hu, density_eq u hu z, euclideanNorm_neg]
  change ((density u z).toNNReal : ℝ) • g (y+z) = (density u (y-(z+y)) : ℂ) * g (z+y)
  rw [Real.coe_toNNReal _ (density_nonneg ..), he, add_comm y z, Complex.real_smul]

end

end SpontaneousStochasticity.PathResults.FreeResponse
