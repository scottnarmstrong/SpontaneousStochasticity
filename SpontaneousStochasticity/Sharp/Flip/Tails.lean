module

public import SpontaneousStochasticity.Sharp.Flip.Density
import SpontaneousStochasticity.Classical.CubeGeometry
import Homogenization.Sobolev.Fractional.ContinuousInterpolation.UnitCubeGeometry

/-! # Gaussian spatial tails and the density bound outside a cube -/

public section

namespace SpontaneousStochasticity.Sharp.Flip

open Homogenization MeasureTheory Set Gauss
open scoped ENNReal NNReal

noncomputable section

variable {d : ℕ}

/-- The Gaussian density integrates to one at positive time. -/
theorem density_integral_one (s : ℝ) (hs : 0 < s) :
    ∫ x : Vec d, density s x = 1 := by
  have hh := integral_density (d := d) s hs (fun _ => 1)
  simp only [mul_one, integral_const, probReal_univ, smul_eq_mul] at hh
  exact hh.symm

/-- A point outside a centered open cube has Euclidean norm at least half
of its side. -/
theorem norm_outside_cube {l : ℝ} (hl : 0 < l) {x : Vec d}
    (hx : x ∉ openCube (0 : Vec d) l) : l / 2 ≤ euclideanNorm x := by
  rw [Classical.openCube_eq_supBall _ hl, Metric.mem_ball, not_lt] at hx
  exact hx.trans (by simpa using (dist_le_euclideanDist x 0))

/-- Gaussian density at unit time decays exponentially outside a centered cube. -/
theorem density_one_point_tail (d : ℕ) :
    ∃ B : ℝ, 0 < B ∧ ∀ l > 0, ∀ x ∉ openCube (0 : Vec d) l,
      density 1 x ≤ B * Real.exp (-l^2/16) := by
  let B := (Real.sqrt (4 * Real.pi * 1))⁻¹ ^ d
  have hB : 0 < B := by dsimp [B]; positivity
  refine ⟨B,hB,fun l hl x hx => ?_⟩
  rw [density_eq 1 (by norm_num)]
  apply mul_le_mul_of_nonneg_left _ hB.le
  apply Real.exp_le_exp.mpr
  have h := pow_le_pow_left₀ (by linarith : 0 ≤ l/2) (norm_outside_cube hl hx) 2
  nlinarith

/-- A wider Gaussian absorbs one half of the decay, proving the integrated
tail estimate without a separate radial integral. -/
theorem density_one_integral_tail (d : ℕ) :
    ∃ B : ℝ, 0 < B ∧ ∀ l > 0,
      (∫ x in (openCube (0 : Vec d) l)ᶜ, density 1 x) ≤
        B * Real.exp (-l^2/32) := by
  let A (s : ℝ) := (Real.sqrt (4 * Real.pi * s))⁻¹ ^ d
  have hA (s : ℝ) (hs : 0 < s) : 0 < A s := by dsimp [A]; positivity
  let B := A 1 / A 2
  have hB : 0 < B := div_pos (hA 1 (by norm_num)) (hA 2 (by norm_num))
  refine ⟨B,hB,fun l hl => ?_⟩
  let Q := openCube (0 : Vec d) l
  let b := B * Real.exp (-l^2/32)
  have hb : 0 ≤ b := by positivity
  have hpoint (x : Vec d) (hx : x ∈ Qᶜ) : density 1 x ≤ b * density 2 x := by
    have h := pow_le_pow_left₀ (by linarith : 0 ≤ l/2) (norm_outside_cube hl hx) 2
    rw [density_eq 1 (by norm_num), density_eq 2 (by norm_num)]
    change A 1 * _ ≤ b * (A 2 * _)
    have he : b * (A 2 * Real.exp (-(euclideanNorm x ^ 2) / (4 * 2))) =
        A 1 * Real.exp (-l^2/32 - euclideanNorm x ^ 2 / 8) := by
      dsimp [b,B]
      rw [show (4 : ℝ) * 2 = 8 by norm_num]
      rw [show A 1 / A 2 * Real.exp (-l^2/32) * (A 2 * Real.exp (-euclideanNorm x^2/8)) =
        (A 1 * A 2 / A 2) * (Real.exp (-l^2/32) * Real.exp (-euclideanNorm x^2/8)) by ring,
        ← Real.exp_add, mul_div_cancel_right₀ _ (hA 2 (by norm_num)).ne', sub_eq_add_neg]
      congr 2
      ring
    rw [he]
    apply mul_le_mul_of_nonneg_left _ (hA 1 (by norm_num)).le
    exact Real.exp_le_exp.mpr (by nlinarith)
  have hQm : MeasurableSet Q := by
    rw [show Q = openCube (0 : Vec d) l from rfl, Classical.openCube_eq_supBall _ hl]
    exact Metric.isOpen_ball.measurableSet
  calc
    _ ≤ ∫ x in Qᶜ, b * density 2 x := setIntegral_mono_on
      (density_integrable 1).integrableOn ((density_integrable 2).const_mul b).integrableOn
        hQm.compl hpoint
    _ ≤ ∫ x : Vec d, b * density 2 x :=
      setIntegral_le_integral ((density_integrable 2).const_mul b)
        (ae_of_all _ (fun x => mul_nonneg hb (density_nonneg _ _)))
    _ = _ := by rw [integral_const_mul, density_integral_one 2 (by norm_num), mul_one]

/-- The wider Gaussian used to envelope heat averages has the same
quadratic exponential tail with a fixed wider length. -/
theorem density_twenty_integral_tail (d : ℕ) :
    ∃ B : ℝ, 0 < B ∧ ∀ l > 0,
      (∫ x in (openCube (0 : Vec d) l)ᶜ, density 20 x) ≤
        B * Real.exp (-l^2/640) := by
  let A (s : ℝ) := (Real.sqrt (4 * Real.pi * s))⁻¹ ^ d
  have hA (s : ℝ) (hs : 0 < s) : 0 < A s := by dsimp [A]; positivity
  let B := A 20 / A 40
  have hB : 0 < B := div_pos (hA 20 (by norm_num)) (hA 40 (by norm_num))
  refine ⟨B,hB,fun l hl => ?_⟩
  let Q := openCube (0 : Vec d) l
  let b := B * Real.exp (-l^2/640)
  have hb : 0 ≤ b := by positivity
  have hpoint (x : Vec d) (hx : x ∈ Qᶜ) : density 20 x ≤ b * density 40 x := by
    have h := pow_le_pow_left₀ (by linarith : 0 ≤ l/2) (norm_outside_cube hl hx) 2
    rw [density_eq 20 (by norm_num), density_eq 40 (by norm_num)]
    change A 20 * _ ≤ b * (A 40 * _)
    have he : b * (A 40 * Real.exp (-(euclideanNorm x ^ 2) / (4 * 40))) =
        A 20 * Real.exp (-l^2/640 - euclideanNorm x ^ 2 / 160) := by
      dsimp [b,B]
      rw [show (4 : ℝ) * 40 = 160 by norm_num]
      rw [show A 20 / A 40 * Real.exp (-l^2/640) * (A 40 * Real.exp (-euclideanNorm x^2/160)) =
        (A 20 * A 40 / A 40) * (Real.exp (-l^2/640) * Real.exp (-euclideanNorm x^2/160)) by ring,
        ← Real.exp_add, mul_div_cancel_right₀ _ (hA 40 (by norm_num)).ne', sub_eq_add_neg]
      congr 2
      ring
    rw [he]
    apply mul_le_mul_of_nonneg_left _ (hA 20 (by norm_num)).le
    exact Real.exp_le_exp.mpr (by nlinarith)
  have hQm : MeasurableSet Q := by
    rw [show Q = openCube (0 : Vec d) l from rfl, Classical.openCube_eq_supBall _ hl]
    exact Metric.isOpen_ball.measurableSet
  calc
    _ ≤ ∫ x in Qᶜ, b * density 40 x := setIntegral_mono_on
      (density_integrable 20).integrableOn ((density_integrable 40).const_mul b).integrableOn
        hQm.compl hpoint
    _ ≤ ∫ x : Vec d, b * density 40 x :=
      setIntegral_le_integral ((density_integrable 40).const_mul b)
        (ae_of_all _ (fun x => mul_nonneg hb (density_nonneg _ _)))
    _ = _ := by rw [integral_const_mul, density_integral_one 40 (by norm_num), mul_one]

end

end SpontaneousStochasticity.Sharp.Flip
