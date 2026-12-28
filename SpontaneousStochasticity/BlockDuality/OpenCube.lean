module

public import SpontaneousStochasticity.Statements.Defs.OpenCube
public import Homogenization.Sobolev.FiniteLpExponent

/-! # The open-domain carrier of centered triadic loads -/

public section

namespace SpontaneousStochasticity.BlockDuality

open Homogenization MeasureTheory

/-- The centered triadic domain realizes the source's open cube at every integer scale. -/
theorem block_openCube_origin {d : ℕ} (n : ℤ) :
    openCube (0 : Vec d) ((3 : ℝ) ^ n) = openCubeSet (originCube d n) := by
  ext x
  simp only [openCube, Set.mem_pi, Set.mem_univ, Set.mem_Ioo, Pi.zero_apply, zero_sub,
    zero_add, forall_const, mem_openCubeSet_originCube_iff, div_eq_mul_inv]
  simp only [mul_comm ((3 : ℝ) ^ n), neg_mul, one_mul]

/-- Normalizing the cube measure preserves the source's square-integrability premise. -/
theorem block_memLp_normalized_origin_iff {d : ℕ} (n : ℤ) (w : Vec d → Vec d) :
    MemLp (fun x => HilbertVec.ofVec (w x)) 2 (normalizedCubeMeasure (originCube d n)) ↔
      MemLp (fun x => HilbertVec.ofVec (w x)) 2
        (volume.restrict (openCube (0 : Vec d) ((3 : ℝ) ^ n))) := by
  rw [block_openCube_origin,
    ← cubeBoundedMeasurableDomain_restrictedVolume_eq_restrict_openCubeSet,
    ← cubeBoundedMeasurableDomain_normalizedVolume_eq_normalizedCubeMeasure]
  exact (cubeBoundedMeasurableDomain (originCube d n)).memLp_normalizedVolume_iff 2 _

/-- Integration against the normalized triadic measure gives the average on the open cube. -/
theorem block_normalized_origin_eq_openCube {d : ℕ} (n : ℤ) :
    normalizedCubeMeasure (originCube d n) =
      (volume (openCube (0 : Vec d) ((3 : ℝ) ^ n)))⁻¹ •
        volume.restrict (openCube (0 : Vec d) ((3 : ℝ) ^ n)) := by
  let Q := originCube d n
  have hvol : ENNReal.ofReal (cubeVolume Q) = volume (cubeSet Q) := by
    rw [← volume_cubeSet_toReal, ENNReal.ofReal_toReal (volume_cubeSet_lt_top Q).ne]
  rw [block_openCube_origin, normalizedCubeMeasure, cubeMeasure,
    volume_restrict_cubeSet_eq_volume_restrict_openCubeSet,
    volume_openCubeSet_eq_volume_cubeSet, ← hvol, ENNReal.ofReal_inv_of_pos (cubeVolume_pos Q)]

end SpontaneousStochasticity.BlockDuality
