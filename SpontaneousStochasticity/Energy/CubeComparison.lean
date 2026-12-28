module

public import SpontaneousStochasticity.Interfaces.Energy
import SpontaneousStochasticity.Classical.CubeGeometry

/-! # Comparison of normalized energies on concentric cubes -/

public section

namespace SpontaneousStochasticity.Energy

open Algsuperdiff.Section4.Support Homogenization MeasureTheory

/-- At fixed molecular and effective diffusivities, restriction to a smaller
concentric cube costs the square root of the volume ratio. -/
theorem block_energy_le_of_scale_le {d : ℕ} (z : Vec d) (ν σ : ℝ)
    (g : Vec d → Vec d) {r s : ℝ} (hrs : r ≤ s)
    (hg : IntegrableOn (fun x => ‖HilbertVec.ofVec (g x)‖ ^ 2)
      (openCube z ((3 : ℝ) ^ s))) :
    Interfaces.Energy.blockNormalizedEnergy ν σ (openCube z ((3 : ℝ) ^ r)) g ≤
      (3 : ℝ) ^ ((s - r) * (d : ℝ) / 2) *
        Interfaces.Energy.blockNormalizedEnergy ν σ (openCube z ((3 : ℝ) ^ s)) g := by
  let Q := openCube z ((3 : ℝ) ^ r)
  let R := openCube z ((3 : ℝ) ^ s)
  have h3 : (0 : ℝ) < 3 := by norm_num
  have hr : 0 < (3 : ℝ) ^ r := Real.rpow_pos_of_pos h3 _
  have hs : 0 < (3 : ℝ) ^ s := Real.rpow_pos_of_pos h3 _
  have hsub : Q ⊆ R := by
    change openCube z _ ⊆ openCube z _
    rw [Classical.openCube_eq_supBall z hr, Classical.openCube_eq_supBall z hs]
    exact Metric.ball_subset_ball
      (div_le_div_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le (by norm_num) hrs)
        (by norm_num))
  have hvol (t : ℝ) : (volume (openCube z ((3 : ℝ) ^ t))).toReal =
      ((3 : ℝ) ^ t) ^ d := by
    rw [Classical.volume_openCube_side z (Real.rpow_pos_of_pos h3 t),
      ENNReal.toReal_ofReal (by positivity)]
  have hQ : 0 < (volume Q).toReal := by
    change 0 < (volume (openCube z ((3 : ℝ) ^ r))).toReal
    rw [hvol]
    positivity
  have hR : 0 < (volume R).toReal := by
    change 0 < (volume (openCube z ((3 : ℝ) ^ s))).toReal
    rw [hvol]
    positivity
  have hratio : Real.sqrt ((volume R).toReal / (volume Q).toReal) =
      (3 : ℝ) ^ ((s - r) * (d : ℝ) / 2) := by
    dsimp only [Q, R]
    rw [hvol, hvol, ← div_pow, ← Real.rpow_sub h3, ← Real.rpow_natCast,
      ← Real.rpow_mul h3.le, Real.sqrt_eq_rpow, ← Real.rpow_mul h3.le]
    congr 1
    ring
  have h := normalizedL2On_le_of_subset hsub hR hQ hg
  rw [hratio] at h
  change Real.sqrt (ν / σ) * _ ≤ _
  exact (mul_le_mul_of_nonneg_left h (Real.sqrt_nonneg _)).trans_eq (by ring)

/-- Real-scale comparison with the ceiling. -/
theorem block_energy_le_ceiling {d : ℕ} (z : Vec d) (ν σ r : ℝ)
    (g : Vec d → Vec d)
    (hg : IntegrableOn (fun x => ‖HilbertVec.ofVec (g x)‖ ^ 2)
      (openCube z ((3 : ℝ) ^ (⌈r⌉ : ℝ)))) :
    Interfaces.Energy.blockNormalizedEnergy ν σ (openCube z ((3 : ℝ) ^ r)) g ≤
      (3 : ℝ) ^ ((d : ℝ) / 2) *
        Interfaces.Energy.blockNormalizedEnergy ν σ (openCube z ((3 : ℝ) ^ (⌈r⌉ : ℝ))) g := by
  refine (block_energy_le_of_scale_le z ν σ g (Int.le_ceil r) hg).trans ?_
  apply mul_le_mul_of_nonneg_right _ (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  have h : (⌈r⌉ : ℝ) - r ≤ 1 := by linarith only [Int.ceil_lt_add_one r]
  simpa only [one_mul] using
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right h (Nat.cast_nonneg d))
      (by norm_num : (0 : ℝ) ≤ 2))

end SpontaneousStochasticity.Energy
