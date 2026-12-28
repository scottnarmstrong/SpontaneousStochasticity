module

public import SpontaneousStochasticity.FractionalNecas.CubeDual

/-!
# Smooth-test characterization on physical cubes

Normalized pairings and the zero-mean condition transport along the affine
cube map. Rescaling the tests gives the physical smooth unit balls of both
fractional duals.
-/

public section

namespace SpontaneousStochasticity.FractionalNecas

open Homogenization Homogenization.CubeCalderonZygmund MeasureTheory
open scoped ENNReal

noncomputable section

private abbrev SmoothField (d : ℕ) (s : FractionalOrder) :=
  CubeEuclideanWspSmoothTest (originCube d 0) s FiniteLpExponent.two

private def pullTest {d : ℕ} {s : FractionalOrder} (z : Vec d) (r : ℝ)
    (g : SmoothField d s) : SmoothField d s where
  toField x := (r ^ (-s.1)) • g.toField (necasCubeAffine z r x)
  contDiff := (g.contDiff.comp (by unfold necasCubeAffine axisCubeAffine; fun_prop)).const_smul _

private def pushTest {d : ℕ} {s : FractionalOrder} (z : Vec d) (r : ℝ)
    (g : SmoothField d s) : SmoothField d s where
  toField x := (r ^ s.1) • g.toField (axisCubeAffineInv (necasCubeCorner z r) r x)
  contDiff := (g.contDiff.comp (by unfold axisCubeAffineInv; fun_prop)).const_smul _

private theorem pull_push_toField {d : ℕ} {s : FractionalOrder} (z : Vec d)
    {r : ℝ} (hr : 0 < r) (g : SmoothField d s) :
    (pullTest z r (pushTest z r g)).toField = g.toField := by
  funext x
  change r ^ (-s.1) • (r ^ s.1 • g.toField
    (axisCubeAffineInv (necasCubeCorner z r) r (necasCubeAffine z r x))) = _
  rw [axisCubeAffineInv_axisCubeAffine _ hr.ne', smul_smul, ← Real.rpow_add hr, neg_add_cancel,
    Real.rpow_zero, one_smul]

private theorem pull_test_norm {d : ℕ} {s : FractionalOrder} (z : Vec d)
    {r : ℝ} (hr : 0 < r) (g : SmoothField d s) :
    necasUnitTestENorm s (pullTest z r g).toField = necasCubeTestENorm s z r g.toField := by
  change necasUnitTestENorm s (fun x => (r ^ (-s.1)) • (g.toField ∘ necasCubeAffine z r) x) = _
  rw [necas_unit_test_enorm_smul, Real.enorm_eq_ofReal (Real.rpow_nonneg hr.le _),
    ← ENNReal.ofReal_rpow_of_pos hr, necasCubeTestENorm]

private theorem pull_test_mean {d : ℕ} {s : FractionalOrder} (z : Vec d)
    {r : ℝ} (hr : 0 < r) (g : SmoothField d s) (i : Fin d) :
    cubeAverageVec (originCube d 0) (pullTest z r g).toField i =
      r ^ (-s.1) * ∫ x, g.toField x i ∂necasCubeMeasure z r := by
  change cubeAverage (originCube d 0) (fun x =>
    r ^ (-s.1) * g.toField (necasCubeAffine z r x) i) = _
  rw [cubeAverage_eq_integral_normalizedCubeMeasure, integral_const_mul,
    integral_necas_cube_affine z hr (fun x => g.toField x i)]

private theorem pull_test_mean_zero_iff {d : ℕ} {s : FractionalOrder} (z : Vec d)
    {r : ℝ} (hr : 0 < r) (g : SmoothField d s) :
    cubeAverageVec (originCube d 0) (pullTest z r g).toField = 0 ↔
      ∀ i, ∫ x, g.toField x i ∂necasCubeMeasure z r = 0 := by
  constructor
  · intro hm i
    have hi := congrFun hm i
    rw [pull_test_mean z hr] at hi
    exact (mul_eq_zero.mp hi).resolve_left (Real.rpow_pos_of_pos hr _).ne'
  · intro hm
    ext i
    rw [pull_test_mean z hr, hm i, mul_zero, Pi.zero_apply]

private abbrev physicalSmoothPair {d : ℕ} {s : FractionalOrder} (z : Vec d) (r : ℝ)
    (F : Vec d → Vec d) (g : SmoothField d s) : ℝ≥0∞ :=
  ENNReal.ofReal |∫ x, vecDot (F x) (g.toField x) ∂necasCubeMeasure z r|

private abbrev unitSmoothPair {d : ℕ} {s : FractionalOrder} (F : Vec d → Vec d)
    (g : SmoothField d s) : ℝ≥0∞ :=
  ENNReal.ofReal |∫ x, vecDot (F x) (g.toField x) ∂normalizedCubeMeasure (originCube d 0)|

private theorem pull_test_pair {d : ℕ} {s : FractionalOrder} (z : Vec d) {r : ℝ}
    (hr : 0 < r) (F : Vec d → Vec d) (g : SmoothField d s) :
    physicalSmoothPair z r F g =
      (ENNReal.ofReal r) ^ s.1 * unitSmoothPair (F ∘ necasCubeAffine z r) (pullTest z r g) := by
  have heq : (∫ x, vecDot ((F ∘ necasCubeAffine z r) x) ((pullTest z r g).toField x)
      ∂normalizedCubeMeasure (originCube d 0)) =
      r ^ (-s.1) * ∫ x, vecDot (F x) (g.toField x) ∂necasCubeMeasure z r := by
    change (∫ x, vecDot (F (necasCubeAffine z r x))
      (r ^ (-s.1) • g.toField (necasCubeAffine z r x))
      ∂normalizedCubeMeasure (originCube d 0)) = _
    simp_rw [vecDot_smul_right]
    rw [integral_const_mul, integral_necas_cube_affine z hr (fun x => vecDot (F x) (g.toField x))]
  change _ = (ENNReal.ofReal r) ^ s.1 * ENNReal.ofReal |∫ x,
    vecDot ((F ∘ necasCubeAffine z r) x) ((pullTest z r g).toField x)
      ∂normalizedCubeMeasure (originCube d 0)|
  rw [heq, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hr _),
    ENNReal.ofReal_mul (Real.rpow_nonneg hr.le _), ← ENNReal.ofReal_rpow_of_pos hr,
    ← mul_assoc, ← ENNReal.rpow_add _ _ (ENNReal.ofReal_ne_zero_iff.mpr hr) ENNReal.ofReal_ne_top,
    add_neg_cancel, ENNReal.rpow_zero, one_mul]

/-- The full dual is the physical normalized pairing supremum over smooth
tests with additive positive norm at most one. -/
theorem necas_cube_full_dual_eq_smooth_sup {d : ℕ} (s : FractionalOrder) (z : Vec d)
    {r : ℝ} (hr : 0 < r) (F : Vec d → Vec d) :
    necasCubeFullDualENorm s z r F =
      ⨆ g : {g : CubeEuclideanWspSmoothTest (originCube d 0) s FiniteLpExponent.two //
          necasCubeTestENorm s z r g.toField ≤ 1},
        ENNReal.ofReal |∫ x, vecDot (F x) (g.val.toField x) ∂necasCubeMeasure z r| := by
  unfold necasCubeFullDualENorm necasUnitFullDualENorm
  rw [ENNReal.mul_iSup]
  apply le_antisymm
  · refine iSup_le fun g => ?_
    have hn : necasCubeTestENorm s z r (pushTest z r g.val).toField ≤ 1 := by
      rw [← pull_test_norm z hr, pull_push_toField z hr]
      exact g.property
    refine le_iSup_of_le ⟨pushTest z r g.val, hn⟩ ?_
    change _ ≤ physicalSmoothPair z r F (pushTest z r g.val)
    rw [pull_test_pair z hr]
    simp only [unitSmoothPair, pull_push_toField z hr, le_refl]
  · refine iSup_le fun g => ?_
    have hn : necasUnitTestENorm s (pullTest z r g.val).toField ≤ 1 := by
      rw [pull_test_norm z hr]
      exact g.property
    change physicalSmoothPair z r F g.val ≤ _
    rw [pull_test_pair z hr]
    exact le_iSup_of_le ⟨pullTest z r g.val, hn⟩ le_rfl

/-- The mean-free dual uses the same physical unit ball with the additional
condition that every coordinate of the normalized test mean vanishes. -/
theorem necas_cube_meanFree_dual_eq_smooth_sup {d : ℕ} (s : FractionalOrder) (z : Vec d)
    {r : ℝ} (hr : 0 < r) (F : Vec d → Vec d) :
    necasCubeMeanFreeDualENorm s z r F =
      ⨆ g : {g : CubeEuclideanWspSmoothTest (originCube d 0) s FiniteLpExponent.two //
          necasCubeTestENorm s z r g.toField ≤ 1 ∧
            ∀ i, ∫ x, g.toField x i ∂necasCubeMeasure z r = 0},
        ENNReal.ofReal |∫ x, vecDot (F x) (g.val.toField x) ∂necasCubeMeasure z r| := by
  unfold necasCubeMeanFreeDualENorm necasUnitMeanFreeDualENorm
  rw [ENNReal.mul_iSup]
  apply le_antisymm
  · refine iSup_le fun g => ?_
    have hn : necasCubeTestENorm s z r (pushTest z r g.val).toField ≤ 1 := by
      rw [← pull_test_norm z hr, pull_push_toField z hr]
      exact g.property.1
    have hm := (pull_test_mean_zero_iff z hr (pushTest z r g.val)).1
      (by rw [pull_push_toField z hr]; exact g.property.2)
    refine le_iSup_of_le ⟨pushTest z r g.val, hn, hm⟩ ?_
    change _ ≤ physicalSmoothPair z r F (pushTest z r g.val)
    rw [pull_test_pair z hr]
    simp only [unitSmoothPair, pull_push_toField z hr, le_refl]
  · refine iSup_le fun g => ?_
    have hn : necasUnitTestENorm s (pullTest z r g.val).toField ≤ 1 :=
      (pull_test_norm z hr _).trans_le g.property.1
    have hm := (pull_test_mean_zero_iff z hr g.val).2 g.property.2
    change physicalSmoothPair z r F g.val ≤ _
    rw [pull_test_pair z hr]
    exact le_iSup_of_le ⟨pullTest z r g.val, hn, hm⟩ le_rfl

end

end SpontaneousStochasticity.FractionalNecas
