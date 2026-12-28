module

public import SpontaneousStochasticity.Affine.Setup
public import SpontaneousStochasticity.Classical.CampanatoAverages
import Algsuperdiff.Section4.Provider.Regularity.StepSevenEndEmbedding

/-! # Corrector oscillation and restriction to smaller concentric cubes -/

public section

namespace SpontaneousStochasticity.Fixed

open Homogenization MeasureTheory Algsuperdiff.Section4.Support
open scoped ENNReal

/-- The normalized oscillation of a stationary corrector potential against
the affine Dirichlet solution of the same orientation. -/
@[expose] noncomputable def fixedCorrectorOscillation {d : ℕ} [NeZero d]
    (n : ℤ) (φ : Vec d → ℝ) (e : Vec d) {ν L : ℝ} (hν : 0 < ν)
    {a : CoeffField d} (ha : IsEllipticFieldOn ν L (openCube 0 ((3 : ℝ) ^ n)) a) : ℝ :=
  let Q := openCube (0 : Vec d) ((3 : ℝ) ^ n)
  (3 : ℝ) ^ (-n) * (Classical.normalizedCubeOscillation Q φ +
    normalizedL2On Q (fun x => Affine.affineDirichletValue hν ha e x - vecDot e x))

private theorem fixed_triCube_volume_real {d : ℕ} (z : Vec d) (j : ℤ) :
    (volume (openCube z ((3 : ℝ) ^ j))).toReal = (3 : ℝ) ^ ((j : ℝ) * (d : ℝ)) := by
  rw [Classical.volume_openCube_side z (zpow_pos (by norm_num) _), ENNReal.toReal_ofReal (by positivity),
    ← Real.rpow_intCast, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3)]

/-- Restricting the scaled, centered oscillation to a smaller concentric
cube costs precisely the power of the side ratio. -/
theorem fixed_oscillation_restrict {d : ℕ} (z : Vec d) {i j : ℤ} (hij : i ≤ j)
    {φ : Vec d → ℝ} (hφ : MemLp φ 2 (volumeMeasureOn (openCube z ((3 : ℝ) ^ j)))) :
    (3 : ℝ) ^ (-i) * Classical.normalizedCubeOscillation (openCube z ((3 : ℝ) ^ i)) φ ≤
      (3 : ℝ) ^ ((1 + (d : ℝ) / 2) * ((j - i : ℤ) : ℝ)) *
        ((3 : ℝ) ^ (-j) * Classical.normalizedCubeOscillation (openCube z ((3 : ℝ) ^ j)) φ) := by
  let S := openCube z ((3 : ℝ) ^ i)
  let T := openCube z ((3 : ℝ) ^ j)
  have hi : 0 < (3 : ℝ) ^ i := zpow_pos (by norm_num) _
  have hj : 0 < (3 : ℝ) ^ j := zpow_pos (by norm_num) _
  have hSm : MeasurableSet S := by
    change MeasurableSet (openCube z _)
    rw [Classical.openCube_eq_supBall z hi]
    exact Metric.isOpen_ball.measurableSet
  have hST : S ⊆ T := by
    change openCube z _ ⊆ openCube z _
    rw [Classical.openCube_eq_supBall z hi, Classical.openCube_eq_supBall z hj]
    exact Metric.ball_subset_ball
      (div_le_div_of_nonneg_right (zpow_le_zpow_right₀ (by norm_num) hij) (by norm_num))
  have hsV : 0 < (volume S).toReal := by
    rw [fixed_triCube_volume_real]
    positivity
  have htV : 0 < (volume T).toReal := by
    rw [fixed_triCube_volume_real]
    positivity
  have hsfin : volume S ≠ ∞ :=
    (Classical.volume_openCube_side z hi).trans_ne ENNReal.ofReal_ne_top
  let : IsFiniteMeasure (volumeMeasureOn S) := by
    constructor
    rw [volumeMeasureOn, Measure.restrict_apply_univ]
    exact lt_top_iff_ne_top.mpr hsfin
  let : IsFiniteMeasure (volumeMeasureOn T) := by
    constructor
    rw [volumeMeasureOn, Measure.restrict_apply_univ, Classical.volume_openCube_side z hj]
    exact ENNReal.ofReal_lt_top
  have hφS : MemLp φ 2 (volumeMeasureOn S) :=
    hφ.mono_measure (Measure.restrict_mono hST le_rfl)
  have hdiff : MemLp (fun x => φ x - volumeAverage T φ) 2 (volumeMeasureOn T) :=
    hφ.sub (memLp_const _)
  have h := Algsuperdiff.Section4.Provider.Regularity.normalizedL2On_sub_average_le_of_subset
    hST hSm hsV hsfin htV (hφS.integrable one_le_two) hφS.integrable_sq hdiff.integrable_sq
  change _ ≤ (3 : ℝ) ^ ((1 + (d : ℝ) / 2) * ((j - i : ℤ) : ℝ)) *
    ((3 : ℝ) ^ (-j) * Classical.normalizedCubeOscillation T φ)
  calc
    _ ≤ (3 : ℝ) ^ (-i) * (Real.sqrt ((volume T).toReal / (volume S).toReal) *
          Classical.normalizedCubeOscillation T φ) :=
      mul_le_mul_of_nonneg_left h (zpow_pos (by norm_num) _).le
    _ = _ := by
      rw [← mul_assoc, ← mul_assoc, fixed_triCube_volume_real, fixed_triCube_volume_real,
        ← Real.rpow_sub (by norm_num : (0 : ℝ) < 3), Real.sqrt_eq_rpow,
        ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3), ← Real.rpow_intCast, ← Real.rpow_intCast,
        ← Real.rpow_add (by norm_num : (0 : ℝ) < 3), ← Real.rpow_add (by norm_num : (0 : ℝ) < 3)]
      push_cast
      congr 2
      ring

/-- A scale (i) lies below an aligned scale at distance at most
(b+max(X-i,0)), as used for the all-scale restriction. -/
theorem exists_fixed_aligned_scale {b : ℕ} (hb : 0 < b) (X i : ℕ) :
    ∃ k : ℕ, i ≤ X + b * k ∧ X + b * k - i ≤ b + (X - i) := by
  by_cases hi : i ≤ X
  · exact ⟨0, by simpa, by simp⟩
  let t := i - X
  let k := t / b + 1
  have hmod := Nat.mod_add_div t b
  have hlt := Nat.mod_lt t hb
  have he : b * k = b * (t / b) + b := by simp only [k, Nat.mul_add, Nat.mul_one]
  exact ⟨k, by omega, by omega⟩

/-- The progression estimate implies the all-scale estimate at an arbitrary
center and cutoff, with a factor depending on the depth. -/
theorem fixed_oscillation_all_scales {d : ℕ} (z : Vec d) (r : ℤ)
    {b : ℕ} (hb : 0 < b) (X : ℕ) {α C : ℝ} (hα : 0 ≤ α) (hC : 0 ≤ C)
    (φ : Vec d → ℝ)
    (hφ : ∀ i : ℕ, MemLp φ 2 (volumeMeasureOn (openCube z ((3 : ℝ) ^ (r + (i : ℤ))))))
    (haligned : ∀ k : ℕ,
      let j : ℤ := r + ((X + b * k : ℕ) : ℤ)
      (3 : ℝ) ^ (-j) * Classical.normalizedCubeOscillation (openCube z ((3 : ℝ) ^ j)) φ ≤
        C * (3 : ℝ) ^ (-α * ((X + b * k : ℕ) : ℝ))) :
    ∀ i : ℕ,
      let n : ℤ := r + (i : ℤ)
      let D : ℝ := 1 + (d : ℝ) / 2
      (3 : ℝ) ^ (-n) * Classical.normalizedCubeOscillation (openCube z ((3 : ℝ) ^ n)) φ ≤
        (C * (3 : ℝ) ^ (D * (b : ℝ))) * (3 : ℝ) ^ (D * (X : ℝ)) *
          (3 : ℝ) ^ (-α * (i : ℝ)) := by
  intro i n D
  obtain ⟨k, hk, hgap⟩ := exists_fixed_aligned_scale hb X i
  let J := X + b * k
  let j : ℤ := r + (J : ℤ)
  have hn : n ≤ j := add_le_add_right (Int.ofNat_le.mpr hk) _
  have hD : 0 ≤ D := by dsimp only [D]; positivity
  have hJ : (J : ℝ) - (i : ℝ) ≤ (b : ℝ) + (X : ℝ) := by
    have hh := hgap.trans (Nat.add_le_add_left (Nat.sub_le X i) b)
    have hcast : ((J - i : ℕ) : ℝ) ≤ ((b + X : ℕ) : ℝ) := Nat.cast_le.mpr hh
    simpa only [Nat.cast_sub hk, Nat.cast_add, J] using hcast
  have hpow : (3 : ℝ) ^ (D * ((j - n : ℤ) : ℝ)) ≤
      (3 : ℝ) ^ (D * (b : ℝ)) * (3 : ℝ) ^ (D * (X : ℝ)) := by
    rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 3), ← mul_add]
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    apply mul_le_mul_of_nonneg_left _ hD
    simpa only [j, n, add_sub_add_left_eq_sub, Int.cast_sub, Int.cast_natCast] using hJ
  have hdecay : (3 : ℝ) ^ (-α * (J : ℝ)) ≤ (3 : ℝ) ^ (-α * (i : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num)
      (mul_le_mul_of_nonpos_left (Nat.cast_le.mpr hk) (neg_nonpos.mpr hα))
  calc
    _ ≤ (3 : ℝ) ^ (D * ((j - n : ℤ) : ℝ)) *
        ((3 : ℝ) ^ (-j) * Classical.normalizedCubeOscillation (openCube z ((3 : ℝ) ^ j)) φ) :=
      fixed_oscillation_restrict z hn (hφ J)
    _ ≤ ((3 : ℝ) ^ (D * (b : ℝ)) * (3 : ℝ) ^ (D * (X : ℝ))) *
        (C * (3 : ℝ) ^ (-α * (i : ℝ))) :=
      mul_le_mul hpow ((haligned k).trans (mul_le_mul_of_nonneg_left hdecay hC))
        (mul_nonneg (zpow_pos (by norm_num) _).le (normalizedL2On_nonneg _ _)) (by positivity)
    _ = _ := by ring

end SpontaneousStochasticity.Fixed
