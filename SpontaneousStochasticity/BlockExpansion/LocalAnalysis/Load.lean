module

public import SpontaneousStochasticity.BlockExpansion.Interfaces.Estimates
public import Homogenization.Sobolev.Fractional.EuclideanWsp
import SpontaneousStochasticity.Iterate.HalfOrder
import SpontaneousStochasticity.ZeroTraceNegativeNorm.CubeTransport
import SpontaneousStochasticity.Classical.CubeGeometry
import SpontaneousStochasticity.Bilinear.LoadContinuity
import SpontaneousStochasticity.Perturb.HolderCalculus

/-! # Half-order loads in the coordinates of the parent cube -/

public section

namespace SpontaneousStochasticity.BlockExpansion.LocalAnalysis

open Homogenization MeasureTheory Pairing Perturb ZeroTraceNegativeNorm
open Algsuperdiff.Section4.Provider.Regularity
open scoped ENNReal

variable {d : ℕ}

theorem cube_zero (j : ℤ) :
    cube (0 : Vec d) j = openCubeSet (originCube d j) := by
  rw [cube, openCube_eq_translateSet_originCube, translateSet_zero]

theorem cube_translate (z : Vec d) (j : ℤ) :
    cube z j = translateSet z (cube 0 j) := by
  rw [cube_zero, cube, openCube_eq_translateSet_originCube]

theorem cube_open (z : Vec d) (j : ℤ) : IsOpen (cube z j) := by
  rw [cube, Classical.openCube_eq_supBall _ (by positivity)]
  exact Metric.isOpen_ball

theorem cube_compact (z : Vec d) (j : ℤ) : IsCompact (closure (cube z j)) := by
  rw [cube, Classical.closure_openCube_eq_supClosedBall _ (by positivity)]
  exact isCompact_closedBall _ _

theorem memLp_top_cube {E : Type*} [NormedAddCommGroup E] {z : Vec d} {j : ℤ}
    {f : Vec d → E} (hf : ContinuousOn f (closure (cube z j))) :
    MemLp f ∞ (volume.restrict (cube z j)) := by
  obtain ⟨B, hB⟩ := (cube_compact z j).exists_bound_of_continuousOn hf
  have hm := (cube_open z j).measurableSet
  exact memLp_top_of_bound ((hf.mono subset_closure).aestronglyMeasurable hm) B
    ((ae_restrict_mem hm).mono fun x hx => hB x (subset_closure hx))

theorem cube_finite (z : Vec d) (j : ℤ) : IsFiniteMeasure (volume.restrict (cube z j)) :=
  isFiniteMeasure_restrict.mpr (by
    rw [cube, Classical.volume_openCube_side _ (by positivity)]
    exact ENNReal.ofReal_ne_top)

theorem shift_mem {x z : Vec d} {j : ℤ} (hx : x ∈ openCubeSet (originCube d j)) :
    x + z ∈ cube z j := by
  rw [cube, openCube_eq_translateSet_originCube, mem_translateSet_iff_sub_mem,
    add_sub_cancel_right]
  exact hx

/-- Decreasing the exponent costs the corresponding power of the diameter. -/
theorem downgrade {E : Type*} [NormedAddCommGroup E] {α θ : ℝ} {z : Vec d} {j : ℤ}
    {f : Vec d → E} (hf : pairingHolderSeminormOn (cube z j) α f < ∞)
    (hθ : 0 < θ) (ht : θ ≤ α) {x y : Vec d} (hx : x ∈ cube z j) (hy : y ∈ cube z j) :
    ‖f x - f y‖ ≤ (pairingHolderSeminormOn (cube z j) α f).toReal *
      ((d : ℝ) * (3 : ℝ) ^ j) ^ (α - θ) * euclideanDist x y ^ θ := by
  rw [mul_assoc]
  exact (perturb_pair_norm_le hf hx hy).trans (mul_le_mul_of_nonneg_left
    (perturb_holder_power_le (by positivity) hθ ht hx hy) ENNReal.toReal_nonneg)

private theorem load_powers (hd : 1 ≤ d) (j : ℤ) {α : ℝ} (ha' : α ≤ 1)
    {P J : ℝ} (hp : 0 ≤ P) (hJ : 0 ≤ J) :
    let R := (3 : ℝ) ^ (j + 1)
    R ^ (1 / 2 : ℝ) * (P * ((d : ℝ) * R) ^ (α - 3 / 4) * J *
      (3 : ℝ) ^ (((j + 1 : ℤ) : ℝ) / 4)) ≤
      (3 * (d : ℝ) * J) * (3 : ℝ) ^ (α * (j : ℝ)) * P := by
  intro R
  have hr : 0 < R := by unfold R; positivity
  have hdim : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hd' : (d : ℝ) ^ (α - 3 / 4) ≤ d := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hdim
      (show α - 3 / 4 ≤ 1 by linarith)
  have he : (3 : ℝ) ^ (((j + 1 : ℤ) : ℝ) / 4) = R ^ (1 / 4 : ℝ) := by
    unfold R
    rw [← Real.rpow_intCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3)]
    congr 1
    ring
  have hscale : R ^ (1 / 2 : ℝ) * R ^ (α - 3 / 4) * R ^ (1 / 4 : ℝ) ≤
      (3 : ℝ) ^ (α * (j : ℝ)) * 3 := by
    rw [← Real.rpow_add hr, ← Real.rpow_add hr, show 1 / 2 + (α - 3 / 4) + 1 / 4 = α by ring]
    unfold R
    rw [← Real.rpow_intCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3)]
    push_cast
    rw [show ((j : ℝ) + 1) * α = α * (j : ℝ) + α by ring,
      Real.rpow_add (by norm_num : (0 : ℝ) < 3)]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 3) ha'
  rw [he, Real.mul_rpow (Nat.cast_nonneg _) hr.le]
  calc
    _ = P * J * (d : ℝ) ^ (α - 3 / 4) * (R ^ (1 / 2 : ℝ) * R ^ (α - 3 / 4) * R ^ (1 / 4 : ℝ)) := by ring
    _ ≤ P * J * d * ((3 : ℝ) ^ (α * (j : ℝ)) * 3) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hd' (by positivity)) hscale (by positivity) (by positivity)
    _ = _ := by ring

/-- The order one-half seminorm in centered coordinates is controlled by
the physical Hölder load one scale below the parent, including Lipschitz loads. -/
theorem half_load (hd : 1 ≤ d) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ (j : ℤ) (z : Vec d) (α : ℝ), 3 / 4 ≤ α → α ≤ 1 →
      ∀ F : Vec d → Vec d,
      let U := cube z (j + 1)
      let Q := originCube d (j + 1)
      let G := fun x => F (x + z)
      pairingHolderSeminormOn (closure U) α (HilbertVec.ofVec ∘ F) < ∞ →
      MemLp (HilbertVec.ofVec ∘ G) 2 (normalizedCubeMeasure Q) ∧
      MemCubeEuclideanWsp Q ⟨1 / 2, by norm_num⟩ FiniteLpExponent.two G ∧
      cubeBesovScaleWeight (-(1 / 2)) Q *
        (cubeEuclideanWspESeminorm Q ⟨1 / 2, by norm_num⟩ FiniteLpExponent.two G).toReal ≤
        B * (3 : ℝ) ^ (α * (j : ℝ)) *
          (pairingHolderSeminormOn U α (HilbertVec.ofVec ∘ F)).toReal := by
  let J := Real.sqrt (radialKernelConst d ((d : ℝ) - 1 / 2))
  have hJ : 0 ≤ J := Real.sqrt_nonneg _
  refine ⟨max 1 (3 * d * J), le_max_left .., ?_⟩
  intro j z α ha ha' F U Q G hf
  let P := (pairingHolderSeminormOn U α (HilbertVec.ofVec ∘ F)).toReal
  let R := (3 : ℝ) ^ (j + 1)
  have hp : 0 ≤ P := ENNReal.toReal_nonneg
  have hf' := lt_of_le_of_lt (perturb_holder_mono subset_closure) hf
  have hc := Bilinear.bilinear_continuousOn_of_finite_holder (by linarith only [ha]) hf
  have hg : ContinuousOn G (openCubeSet Q) := by
    have hc' : ContinuousOn F (closure U) :=
      (HilbertVec.continuousLinearEquivVec d).continuous.comp_continuousOn hc
    exact hc'.comp (continuous_id.add continuous_const).continuousOn
      fun _ hx => subset_closure (shift_mem hx)
  have hmem : MemLp (HilbertVec.ofVec ∘ G) 2 (normalizedCubeMeasure Q) := by
    rw [normalizedCubeMeasure, cubeMeasure, volume_restrict_cubeSet_eq_volume_restrict_openCubeSet Q]
    apply MemLp.smul_measure _ ENNReal.ofReal_ne_top
    have hQ : openCubeSet Q = cube (0 : Vec d) (j + 1) := (cube_zero _).symm
    rw [hQ]
    let := cube_finite (0 : Vec d) (j + 1)
    apply MemLp.mono_exponent _ le_top
    apply memLp_top_cube
    exact hc.comp (continuous_id.add continuous_const).continuousOn
      (Set.MapsTo.closure (fun _ hx => shift_mem (hQ.symm ▸ hx)) (continuous_id.add continuous_const))
  obtain ⟨hW, hb⟩ := Iterate.rate_halfOrder_load hd (j + 1) G
    (show 0 ≤ P * ((d : ℝ) * R) ^ (α - 3 / 4) by positivity) hg (by
      intro x hx y hy
      have hh := downgrade hf' (by norm_num : (0 : ℝ) < 3 / 4) ha
        (shift_mem hx) (shift_mem hy)
      rw [euclideanDist_add_right] at hh
      exact hh)
  refine ⟨hmem, hW, ?_⟩
  have hb' := ENNReal.toReal_mono ENNReal.ofReal_ne_top hb
  rw [ENNReal.toReal_ofReal (by positivity)] at hb'
  unfold cubeBesovScaleWeight
  rw [neg_neg]
  refine (mul_le_mul_of_nonneg_left hb' (by positivity : 0 ≤ R ^ (1 / 2 : ℝ))).trans ?_
  exact (load_powers hd j ha' hp hJ).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right ..) (by positivity)) hp)

end SpontaneousStochasticity.BlockExpansion.LocalAnalysis
