module

public import SpontaneousStochasticity.Statements.Defs.OpenCube
public import Homogenization.Sobolev.H1
public import Homogenization.CoarseGraining.Definitions
import SpontaneousStochasticity.Classical.CubeGeometry
import Algsuperdiff.Section4.Support.NormalizedL2
import Homogenization.PDE.DirichletRHS
import Homogenization.Book.Ch01.Theorems.NormScaling

/-! # Restriction and normalization of the stationary energy -/

public section

namespace SpontaneousStochasticity.Fixed

open Homogenization MeasureTheory Algsuperdiff.Section4.Support
open scoped ENNReal Pointwise

/-- The energy on the first inner cube above the depth bounds the base-cube
energy with the volume cost. -/
theorem fixed_base_energy_restrict {d : ℕ} (z : Vec d) (r : ℤ) (X b : ℕ)
    (hb : 1 ≤ b) {ν s B : ℝ} (hν : 0 ≤ ν) (hs : 0 < s)
    (u : H1Function (openCube z ((3 : ℝ) ^ (r + (X : ℤ) + (b : ℤ) - 1))))
    (hB : (ν / s) * volumeAverage (openCube z ((3 : ℝ) ^ (r + (X : ℤ) + (b : ℤ) - 1)))
      (fun x => vecNormSq (u.grad x)) ≤ B) :
    ν * volumeAverage (openCube z ((3 : ℝ) ^ r)) (fun x => vecNormSq (u.grad x)) ≤
      (B * (3 : ℝ) ^ (d * (b - 1))) * (3 : ℝ) ^ (d * X) * s := by
  let j := r + (X : ℤ) + (b : ℤ) - 1
  let U := openCube z ((3 : ℝ) ^ j)
  let V := openCube z ((3 : ℝ) ^ r)
  have hr : 0 < (3 : ℝ) ^ r := zpow_pos (by norm_num) _
  have hj : 0 < (3 : ℝ) ^ j := zpow_pos (by norm_num) _
  have he (k : ℤ) : (volume (openCube z ((3 : ℝ) ^ k))).toReal = ((3 : ℝ) ^ k) ^ d := by
    rw [Classical.volume_openCube_side z (zpow_pos (by norm_num) _), ENNReal.toReal_ofReal (by positivity)]
  have hU : 0 < (volume U).toReal := by rw [he]; positivity
  have hV : 0 < (volume V).toReal := by rw [he]; positivity
  have hsub : V ⊆ U := by
    change openCube z _ ⊆ openCube z _
    rw [Classical.openCube_eq_supBall z hr, Classical.openCube_eq_supBall z hj]
    exact Metric.ball_subset_ball
      (div_le_div_of_nonneg_right (zpow_le_zpow_right₀ (by norm_num) (by dsimp only [j]; omega))
        (by norm_num))
  have hvol : (volume U).toReal / (volume V).toReal = (3 : ℝ) ^ (d * (b - 1)) * (3 : ℝ) ^ (d * X) := by
    rw [he, he, ← div_pow, ← zpow_sub₀ (by norm_num : (3 : ℝ) ≠ 0)]
    have hk : j - r = (((b - 1 : ℕ) + X : ℕ) : ℤ) := by dsimp only [j]; omega
    rw [hk, zpow_natCast, ← pow_mul, Nat.mul_comm, Nat.mul_add, pow_add]
  let f := fun x => vecNormSq (u.grad x)
  have h := volumeAverage_le_of_subset (f := f) hsub hU hV (fun x => vecNormSq_nonneg (u.grad x))
    (integrableOn_vecNormSq_h1Grad u)
  have hnorm : (ν / s) * volumeAverage U f ≤ B := hB
  have hs' : s * ((ν / s) * volumeAverage V f) = ν * volumeAverage V f := by
    field_simp
  rw [← hs']
  calc
    _ ≤ s * (((volume U).toReal / (volume V).toReal) *
          ((ν / s) * volumeAverage U f)) := mul_le_mul_of_nonneg_left
        ((mul_le_mul_of_nonneg_left h (div_nonneg hν hs.le)).trans_eq (by ring)) hs.le
    _ ≤ s * (((volume U).toReal / (volume V).toReal) * B) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hnorm (div_nonneg hU.le hV.le)) hs.le
    _ = _ := by rw [hvol]; ring

/-- On pulling back the spatial argument, the gradient energy carries only
the normalization factor from the viscosity. -/
theorem fixed_energy_normalize {d : ℕ} (z : Vec d) (r : ℤ) (ν s : ℝ) (U : Set (Vec d))
    (G : Vec d → Vec d) :
    (ν / s) * volumeAverage U (fun x => vecNormSq (G (z + (3 : ℝ) ^ r • x))) =
      s⁻¹ * (ν * volumeAverage (translateSet z ((3 : ℝ) ^ r • U)) (fun x => vecNormSq (G x))) := by
  rw [Book.Ch01.volumeAverage_translateSet_smul_set_comp_affine_of_pos
    (zpow_pos (by norm_num) _) z U]
  simp_rw [add_comm z]
  ring

end SpontaneousStochasticity.Fixed
