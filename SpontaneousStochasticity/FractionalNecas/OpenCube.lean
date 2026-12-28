module

public import SpontaneousStochasticity.Statements.Defs.OpenCube
public import Homogenization.Sobolev.Foundations.CubeCalderonZygmund.AxisCubeHarmonicCovariance
import Homogenization.Sobolev.Fractional.ContinuousInterpolation.ContinuousDiscreteKBridge

/-!
# Affine coordinates on the open cube

The CoarseGraining axis cube is parametrized by its lower corner. The open
cube here is parametrized by its center. The gradient-preserving pullback
also divides the function by the side length.
-/

public section

namespace SpontaneousStochasticity.FractionalNecas

open Homogenization Homogenization.CubeCalderonZygmund MeasureTheory
open scoped ENNReal Pointwise

/-- Lower corner in CoarseGraining's parametrization. -/
noncomputable abbrev necasCubeCorner {d : ℕ} (z : Vec d) (r : ℝ) : Vec d :=
  fun i => z i - r / 2

/-- The probability measure on the open cube with center z and side r. -/
noncomputable abbrev necasCubeMeasure {d : ℕ} (z : Vec d) (r : ℝ) : Measure (Vec d) :=
  axisCubeNormalizedMeasure (necasCubeCorner z r) r

/-- The affine map from the centered unit cube to the physical cube. -/
noncomputable abbrev necasCubeAffine {d : ℕ} (z : Vec d) (r : ℝ) : Vec d → Vec d :=
  axisCubeAffine (necasCubeCorner z r) r

theorem necas_cube_eq_axisCube {d : ℕ} (z : Vec d) (r : ℝ) :
    openCube z r = axisCube (necasCubeCorner z r) r := by
  ext x
  change (∀ i ∈ Set.univ, x i ∈ Set.Ioo (z i - r / 2) (z i + r / 2)) ↔
    (∀ i ∈ Set.univ, x i ∈ Set.Ioo (z i - r / 2) (z i - r / 2 + r))
  simp only [Set.mem_univ, true_implies, Set.mem_Ioo,
    show ∀ a : ℝ, a - r / 2 + r = a + r / 2 by intro a; ring]

theorem necas_cube_affine_apply {d : ℕ} (z : Vec d) (r : ℝ) (x : Vec d) :
    necasCubeAffine z r x = r • x + z := by
  ext i
  simp [axisCubeAffine, axisCubeCenter]

theorem necas_cube_measure_eq_restrict {d : ℕ} (z : Vec d) {r : ℝ} (hr : 0 < r) :
    necasCubeMeasure z r = ENNReal.ofReal ((r ^ d)⁻¹) • volume.restrict (openCube z r) := by
  rw [necas_cube_eq_axisCube]
  exact axisCubeNormalizedMeasure_eq_smul_volume_restrict _ _ hr

theorem necas_cube_affine_measurePreserving {d : ℕ} (z : Vec d) (r : ℝ) :
    MeasurePreserving (necasCubeAffine z r)
      (normalizedCubeMeasure (originCube d 0)) (necasCubeMeasure z r) := by
  rw [normalizedCubeMeasure_originCube_zero_eq_volumeMeasureOn_openCubeSet]
  exact measurePreserving_axisCubeAffine _ r

private theorem cast_h10_apply {d : ℕ} {U V : Set (Vec d)} (h : U = V)
    (u : H10Function U) (x : Vec d) :
    (h ▸ u : H10Function V).toH1Function x = u.toH1Function x := by
  cases h
  rfl

private theorem cast_h10_grad {d : ℕ} {U V : Set (Vec d)} (h : U = V)
    (u : H10Function U) (x : Vec d) :
    (h ▸ u : H10Function V).toH1Function.grad x = u.toH1Function.grad x := by
  cases h
  rfl

/-- Pull a zero-trace function back to the unit cube in gradient-preserving
normalization. -/
theorem exists_necas_unit_gradient_pullback {d : ℕ} (z : Vec d) {r : ℝ} (hr : 0 < r)
    (u : H10Function (openCube z r)) :
    ∃ U : H10Function (openCubeSet (originCube d 0)),
      (∀ x, U.toH1Function x = r⁻¹ * u.toH1Function (necasCubeAffine z r x)) ∧
      (∀ x, U.toH1Function.grad x = u.toH1Function.grad (necasCubeAffine z r x)) := by
  let S := openCubeSet (originCube d 0)
  have h : openCube z r = translateSet z (r • S) := by
    rw [necas_cube_eq_axisCube, axisCube_eq_translateSet_smul_openCubeSet_originCube_zero _ _ hr]
    congr 1
    ext i
    simp [axisCubeCenter]
  let V : H10Function (r • S) := H10Function.untranslate z (h ▸ u)
  use r⁻¹ • V.unscale hr
  constructor
  · intro x
    change (r⁻¹ • (V.unscale hr).toH1Function).toFun x = _
    simp only [H1Function.smul_toFun,
      H10Function.unscale_toH1Function, H1Function.unscale_toFun,
      necas_cube_affine_apply]
    change r⁻¹ * (H10Function.untranslate z (h ▸ u)).toH1Function (r • x) = _
    rw [H10Function.untranslate_toH1Function, H1Function.untranslate_toFun, cast_h10_apply]
  · intro x
    change (r⁻¹ • (V.unscale hr).toH1Function).grad x = _
    simp only [H1Function.smul_grad,
      H10Function.unscale_toH1Function, H1Function.unscale_grad, smul_smul,
      inv_mul_cancel₀ hr.ne', one_smul, necas_cube_affine_apply]
    change (H10Function.untranslate z (h ▸ u)).toH1Function.grad (r • x) = _
    rw [H10Function.untranslate_toH1Function, H1Function.untranslate_grad, cast_h10_grad]

end SpontaneousStochasticity.FractionalNecas
