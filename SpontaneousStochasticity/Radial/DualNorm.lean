module

public import SpontaneousStochasticity.FractionalNecas.SmoothTests
public import Homogenization.Sobolev.Fractional.EuclideanWspSmoothDual
import SpontaneousStochasticity.BlockDuality.OpenCube
import SpontaneousStochasticity.Classical.CubeGeometry
import SpontaneousStochasticity.FractionalNecas.PhysicalTest

/-! # The fractional duals in the centered triadic coordinates -/

public section

namespace SpontaneousStochasticity.Radial

open Homogenization MeasureTheory FractionalNecas
open scoped ENNReal

theorem radial_normalized_origin_eq {d : ℕ} (k : ℤ) :
    normalizedCubeMeasure (originCube d k) = necasCubeMeasure 0 ((3 : ℝ) ^ k) := by
  have hr : 0 < (3 : ℝ) ^ k := by positivity
  rw [BlockDuality.block_normalized_origin_eq_openCube, necas_cube_measure_eq_restrict _ hr,
    Classical.volume_openCube_side _ hr, ENNReal.ofReal_inv_of_pos (pow_pos hr d)]

private theorem radial_power_norm_le_additive {d : ℕ} (k : ℤ) (s : FractionalOrder)
    (g : CubeEuclideanWspSmoothTest (originCube d k) s FiniteLpExponent.two) :
    cubeEuclideanWspFullENorm (originCube d k) s FiniteLpExponent.two g.toField ≤
      necasCubeTestENorm s 0 ((3 : ℝ) ^ k) g.toField := by
  let Q := originCube d k
  let r := (3 : ℝ) ^ k
  have hr : 0 < r := by dsimp [r]; positivity
  have hL : MemLp (fun x => HilbertVec.ofVec (g.toField x)) 2 (normalizedCubeMeasure Q) := by
    simpa only [FiniteLpExponent.two_exponent,
      CubeEuclideanWspSmoothTest.toCubeEuclideanWspField_toField] using
      g.toCubeEuclideanWspField.euclideanMemLp
  have hgSem : Gagliardo.gagliardoCubeMeasure Q =
      (normalizedCubeMeasure Q).prod (volume.restrict (openCube (0 : Vec d) r)) := by
    rw [BlockDuality.block_openCube_origin]
    unfold Gagliardo.gagliardoCubeMeasure cubeMeasure
    rw [volume_restrict_cubeSet_eq_volume_restrict_openCubeSet]
  rw [necas_cube_test_enorm_eq_physical s _ hr g.contDiff.continuous.measurable
    (radial_normalized_origin_eq k ▸ hL), ← radial_normalized_origin_eq, ← hgSem,
    ← necas_unit_euclideanLpENorm_eq Q g.toField hL]
  let A := (ENNReal.ofReal r) ^ (-s.1) *
    (cubeBoundedMeasurableDomain Q).normalizedEuclideanLpENorm 2 g.toField
  let B := cubeEuclideanWspESeminorm Q s FiniteLpExponent.two g.toField
  have hnorm : cubeEuclideanWspFullENorm Q s FiniteLpExponent.two g.toField =
      (A ^ (2 : ℝ) + B ^ (2 : ℝ)) ^ (1 / 2 : ℝ) := by
    simp only [A, B, Q, r, cubeEuclideanWspFullENorm, cubeEuclideanWspScalePowerWeight,
      cubeScaleFactor_originCube, FiniteLpExponent.two_exponent, ENNReal.toReal_ofNat, one_div,
      ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 2), ← ENNReal.rpow_mul]
  rw [hnorm]
  change (A ^ (2 : ℝ) + B ^ (2 : ℝ)) ^ (1 / 2 : ℝ) ≤ A + B
  have h := ENNReal.rpow_le_rpow
    (ENNReal.add_rpow_le_rpow_add (p := (2 : ℝ)) A B (by norm_num))
    (by norm_num : 0 ≤ (1 / 2 : ℝ))
  rw [← ENNReal.rpow_mul] at h
  norm_num only [show (2 : ℝ) * (1 / 2 : ℝ) = 1 by norm_num, ENNReal.rpow_one] at h
  exact h

/-- The full additive dual on the source cube is bounded by the library's
full smooth dual. This bound retains the tests of nonzero mean. -/
theorem radial_centered_full_dual_le_smoothDual {d : ℕ} (k : ℤ) (s : FractionalOrder)
    (F : CubeEuclideanLpField (originCube d k) FiniteLpExponent.two) :
    necasCubeFullDualENorm s 0 ((3 : ℝ) ^ k) F.toField ≤
      cubeEuclideanNegativeWspSmoothDualENorm (originCube d k) s FiniteLpExponent.two F := by
  have hr : 0 < (3 : ℝ) ^ k := by positivity
  rw [necas_cube_full_dual_eq_smooth_sup _ _ hr, ← radial_normalized_origin_eq,
    cubeEuclideanNegativeWspSmoothDualENorm, FiniteLpExponent.conjugate_two]
  refine iSup_le fun g => ?_
  let G : CubeEuclideanWspSmoothTest (originCube d k) s FiniteLpExponent.two :=
    ⟨g.val.toField, g.val.contDiff⟩
  exact le_iSup_of_le ⟨G, (radial_power_norm_le_additive k s G).trans g.property⟩ le_rfl

end SpontaneousStochasticity.Radial
