module

public import SpontaneousStochasticity.Affine.Setup
import SpontaneousStochasticity.Classical.CubeGeometry
import Algsuperdiff.Section4.Provider.ExcessDecay.SlopeStability
import Algsuperdiff.Section4.Provider.ExcessDecay.OneStepBoundaryHonest
public import Algsuperdiff.Section4.Provider.ExcessDecay.SlopeStabilityEndpoints

/-! # Comparison of the best affine slopes on concentric cubes -/

public section

namespace SpontaneousStochasticity.Fixed

open Homogenization MeasureTheory Algsuperdiff.Section4.Support
open Algsuperdiff.Section4.Provider.ExcessDecay

private theorem fixed_openCube_eq_axisCube {d : ℕ} (z : Vec d) (L : ℝ) :
    openCube z L = axisCube (fun i => z i - L / 2) L := by
  unfold openCube axisCube
  congr 1
  funext i
  congr 1
  ring

private theorem fixed_slope_cube_volume {d : ℕ} (z : Vec d) (j : ℤ) :
    (volume (openCube z ((3 : ℝ) ^ j))).toReal = (3 : ℝ) ^ ((j : ℝ) * (d : ℝ)) := by
  rw [Classical.volume_openCube_side z (zpow_pos (by norm_num) _), ENNReal.toReal_ofReal (by positivity),
    ← Real.rpow_intCast, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3)]

private theorem fixed_raw_excess_eq {d : ℕ} (z : Vec d) (j : ℤ) (u : Vec d → ℝ) :
    affineExcessRaw (openCube z ((3 : ℝ) ^ j)) u =
      (3 : ℝ) ^ j * affineExcessScaled j (openCube z ((3 : ℝ) ^ j)) u := by
  rw [affineExcessScaled, ← mul_assoc, ← zpow_add₀ (by norm_num : (3 : ℝ) ≠ 0),
    add_neg_cancel, zpow_zero, one_mul]

/-- At scales separated by an integer step (b), subtracting two affine
fits bounds the slope change by the sum of their scaled excesses. -/
theorem fixed_affine_slope_comparison {d : ℕ} (z : Vec d) (j b : ℤ) (hb : 0 ≤ b)
    {u : Vec d → ℝ} (hu : MemLp u 2 (volumeMeasureOn (openCube z ((3 : ℝ) ^ j))))
    {c c' : ℝ} {g g' : Vec d}
    (hmin : IsAffineMinimizer (openCube z ((3 : ℝ) ^ j)) u c g)
    (hmin' : IsAffineMinimizer (openCube z ((3 : ℝ) ^ (j - b))) u c' g') :
    slopeMagnitude (g - g') ≤
      (2 * Real.sqrt 3 * (3 : ℝ) ^ ((1 + (d : ℝ) / 2) * (b : ℝ))) *
        (affineExcessScaled j (openCube z ((3 : ℝ) ^ j)) u +
          affineExcessScaled (j - b) (openCube z ((3 : ℝ) ^ (j - b))) u) := by
  let i := j - b
  let W := openCube z ((3 : ℝ) ^ j)
  let V := openCube z ((3 : ℝ) ^ i)
  have hj : 0 < (3 : ℝ) ^ j := zpow_pos (by norm_num) _
  have hi : 0 < (3 : ℝ) ^ i := zpow_pos (by norm_num) _
  have hsub : V ⊆ W := by
    change openCube z _ ⊆ openCube z _
    rw [Classical.openCube_eq_supBall z hi, Classical.openCube_eq_supBall z hj]
    exact Metric.ball_subset_ball
      (div_le_div_of_nonneg_right (zpow_le_zpow_right₀ (by norm_num) (sub_le_self j hb)) (by norm_num))
  have hW : 0 < (volume W).toReal := by rw [fixed_slope_cube_volume]; positivity
  have hV : 0 < (volume V).toReal := by rw [fixed_slope_cube_volume]; positivity
  have haV (a : ℝ) (v : Vec d) : MemLp (affineEval a v) 2 (volumeMeasureOn V) :=
    memLp_affineEval_of_sandwich hi ((Resolvent.killed_openCube_domain z _).isOpen.measurableSet)
      (fixed_openCube_eq_axisCube z _).le a v
  have haW : MemLp (affineEval c g) 2 (volumeMeasureOn W) :=
    memLp_affineEval_of_sandwich hj ((Resolvent.killed_openCube_domain z _).isOpen.measurableSet)
      (fixed_openCube_eq_axisCube z _).le c g
  have hfit := normalizedL2On_affineEval_sub_le hsub hW hV
    (hu.mono_measure (Measure.restrict_mono hsub le_rfl)) haV (hu.sub haW).integrable_sq hmin hmin'
  have hlow : (3 : ℝ) ^ i / (2 * Real.sqrt 3) * slopeMagnitude (g - g') ≤
      normalizedL2On V (affineEval (c - c') (g - g')) := by
    change _ ≤ normalizedL2On (openCube z _) _
    rw [fixed_openCube_eq_axisCube]
    exact normalizedL2On_axisCube_affineEval_ge _ hi _ _
  let R := (3 : ℝ) ^ ((1 + (d : ℝ) / 2) * (b : ℝ))
  have hR : 1 ≤ R := Real.one_le_rpow (by norm_num) (by positivity)
  have hratio : Real.sqrt ((volume W).toReal / (volume V).toReal) * (3 : ℝ) ^ j =
      (3 : ℝ) ^ i * R := by
    rw [fixed_slope_cube_volume, fixed_slope_cube_volume, ← Real.rpow_sub (by norm_num : (0 : ℝ) < 3),
      Real.sqrt_eq_rpow, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3),
      ← Real.rpow_intCast, ← Real.rpow_intCast, ← Real.rpow_add (by norm_num : (0 : ℝ) < 3)]
    dsimp only [R]
    rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 3)]
    congr 1
    dsimp only [i]
    push_cast
    ring
  have h := hlow.trans hfit
  rw [fixed_raw_excess_eq z i, fixed_raw_excess_eq z j, ← mul_assoc, hratio] at h
  have hE : 0 ≤ affineExcessScaled i V u :=
    mul_nonneg (zpow_pos (by norm_num) _).le (affineExcessRaw_nonneg _ _)
  have h' := (le_of_mul_le_mul_left (show (3 : ℝ) ^ i *
      (slopeMagnitude (g - g') / (2 * Real.sqrt 3)) ≤ (3 : ℝ) ^ i *
        (affineExcessScaled i V u + R * affineExcessScaled j W u) by
        convert h using 1 <;> ring) hi)
  have h'' : slopeMagnitude (g - g') / (2 * Real.sqrt 3) ≤
      R * (affineExcessScaled j W u + affineExcessScaled i V u) := by
    rw [mul_add, add_comm]
    exact h'.trans (add_le_add_left (le_mul_of_one_le_left hE hR) _)
  exact ((div_le_iff₀ (by positivity)).mp h'').trans_eq (by ring)

/-- The sublinear corrector controls the excess and the distance between the
best-fit slope and the imposed slope. The reverse bound converts excess and
slope decay back to corrector oscillation. -/
theorem fixed_affine_corrector_endpoints {d : ℕ} [NeZero d] (z : Vec d) (j : ℤ)
    {u : Vec d → ℝ} (hu : MemLp u 2 (volumeMeasureOn (openCube z ((3 : ℝ) ^ j))))
    (e : Vec d) {c : ℝ} {g : Vec d}
    (hmin : IsAffineMinimizer (openCube z ((3 : ℝ) ^ j)) u c g) :
    let Q := openCube z ((3 : ℝ) ^ j)
    let φ := fun x => u x - vecDot e x
    let E := affineExcessScaled j Q u
    let O := oscillationScaled j Q φ
    O ≤ endpointConst d 1 * (E + slopeMagnitude (g - e)) ∧
      E + slopeMagnitude (g - e) ≤ endpointConst d 1 * O := by
  intro Q φ E O
  let L : ℝ := (3 : ℝ) ^ j
  have hL : 0 < L := zpow_pos (by norm_num) _
  have hQm : MeasurableSet Q := (Resolvent.killed_openCube_domain z L).isOpen.measurableSet
  have hQ := fixed_openCube_eq_axisCube z L
  have hφ : φ = fun x => u x - affineEval 0 e x := by
    funext x
    simp only [φ, affineEval, zero_add]
  have hmem : MemLp φ 2 (volumeMeasureOn Q) := by
    rw [hφ]
    exact hu.sub (memLp_affineEval_of_sandwich hL hQm hQ.le 0 e)
  have hraw : affineExcessRaw Q φ = affineExcessRaw Q u :=
    hφ ▸ affineExcessRaw_sub_affineEval Q u 0 e
  have hminφ : IsAffineMinimizer Q φ c (g - e) := by
    change affineDistOn Q φ c (g - e) = affineExcessRaw Q φ
    rw [hraw, ← hmin]
    unfold affineDistOn
    congr 1
    funext x
    have hadd : affineEval 0 e x + affineEval c (g - e) x = affineEval c g x := by
      have he : e + (g - e) = g := by abel
      rw [affineEval_add, zero_add, he]
    rw [hφ]
    dsimp only
    linarith only [hadd]
  have hd : 0 < d := Nat.pos_of_ne_zero (NeZero.ne d)
  have h := endpoint_comparisons_of_axisCubeSandwich hd hL hL zero_lt_one
    (by rw [one_mul]) hQm hQ.ge hQ.le hmem hminφ
  have hn : (volume Q).toReal ^ (-(d : ℝ)⁻¹) = (3 : ℝ) ^ (-j) := by
    rw [fixed_slope_cube_volume, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3),
      ← Real.rpow_intCast, Int.cast_neg]
    congr 1
    have hd' : (d : ℝ) ≠ 0 := by exact_mod_cast (NeZero.ne d)
    field_simp
  have he : affineExcess Q φ = E := by
    rw [affineExcess, hn, hraw]
    rfl
  have ho : oscillationOn Q φ = O := by
    rw [oscillationOn, hn]
    rfl
  rwa [he, ho] at h

end SpontaneousStochasticity.Fixed
