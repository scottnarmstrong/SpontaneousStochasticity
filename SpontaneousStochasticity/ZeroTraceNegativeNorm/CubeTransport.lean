module

public import SpontaneousStochasticity.FractionalNecas.OpenCube

/-!
# Translated triadic norms on open cubes

A cube of side length `3 ^ j` with arbitrary center uses the descendants of
the centered cube of scale `j`, translated by the center.
-/

public section

namespace SpontaneousStochasticity.ZeroTraceNegativeNorm

open Homogenization Homogenization.CubeCalderonZygmund MeasureTheory
open scoped ENNReal

variable {d : ℕ}

theorem openCube_eq_translateSet_originCube (z : Vec d) (j : ℤ) :
    openCube z ((3 : ℝ) ^ j) = translateSet z (openCubeSet (originCube d j)) := by
  ext x
  rw [mem_translateSet_iff_sub_mem]
  change (∀ i ∈ Set.univ, x i ∈ Set.Ioo (z i - (3 : ℝ) ^ j / 2)
    (z i + (3 : ℝ) ^ j / 2)) ↔ x - z ∈ openCubeSet (originCube d j)
  simp only [Set.mem_univ, true_implies, Set.mem_Ioo]
  change (∀ i, z i - (3 : ℝ) ^ j / 2 < x i ∧ x i < z i + (3 : ℝ) ^ j / 2) ↔
    ∀ i, _ < (x - z) i ∧ (x - z) i < _
  simp only [originCube, Pi.zero_apply, Int.cast_zero, zero_sub, zero_add,
    cubeScaleFactor, Pi.sub_apply]
  constructor <;> intro hx i <;> specialize hx i <;> constructor <;> linarith only [hx.1, hx.2]

theorem openCube_eq_openCubeSet_triadic (Q : Homogenization.TriadicCube d) :
    openCube (triadicCubeShift Q) (cubeScaleFactor Q) = openCubeSet Q := by
  rw [cubeScaleFactor, openCube_eq_translateSet_originCube,
    ← openCubeSet_eq_translateSet_originCube_of_triadicCube]

/-- The probability measure on the open cube is the canonical normalized measure
when the center and scale are specified by a triadic cube. -/
theorem necasCubeMeasure_eq_normalizedCubeMeasure_triadic (Q : Homogenization.TriadicCube d) :
    FractionalNecas.necasCubeMeasure (triadicCubeShift Q) (cubeScaleFactor Q) =
      normalizedCubeMeasure Q := by
  have hr : 0 < cubeScaleFactor Q := zpow_pos (by norm_num) Q.scale
  rw [FractionalNecas.necas_cube_measure_eq_restrict _ hr,
    openCube_eq_openCubeSet_triadic, normalizedCubeMeasure, cubeMeasure,
    volume_restrict_cubeSet_eq_volume_restrict_openCubeSet Q, cubeVolume_eq_scaleFactor_pow]

/-- Adding the center preserves the normalized measure from the centered
triadic cube to the physical open cube. -/
theorem measurePreserving_add_openCube (z : Vec d) (j : ℤ) :
    MeasurePreserving (MeasurableEquiv.addRight z)
      (normalizedCubeMeasure (originCube d j))
      (FractionalNecas.necasCubeMeasure z ((3 : ℝ) ^ j)) := by
  let Q := originCube d j
  have hr : 0 < (3 : ℝ) ^ j := zpow_pos (by norm_num) _
  refine ⟨(MeasurableEquiv.addRight z).measurable, ?_⟩
  change Measure.map (· + z) (normalizedCubeMeasure Q) = _
  rw [FractionalNecas.necas_cube_measure_eq_restrict z hr, openCube_eq_translateSet_originCube,
    normalizedCubeMeasure, cubeMeasure, volume_restrict_cubeSet_eq_volume_restrict_openCubeSet Q,
    cubeVolume_eq_scaleFactor_pow, cubeScaleFactor_originCube,
    Measure.map_smul _ (measurable_add_const z).aemeasurable,
    (measurePreserving_addRight_restrict_translateSet z (openCubeSet Q)).map_eq]

end SpontaneousStochasticity.ZeroTraceNegativeNorm
