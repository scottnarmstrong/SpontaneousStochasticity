module

public import SpontaneousStochasticity.Statements.Defs.OpenCube
public import Algsuperdiff.Section4.Support.AffineExcess
public import Homogenization.Multiscale.NormalizedNorms
public import Homogenization.Multiscale.CubeAverage
import SpontaneousStochasticity.ZeroTraceNegativeNorm.CubeTransport
import Homogenization.Book.Ch01.Theorems.NormScaling

/-!
# Normalized quantities in translated cube coordinates

Normalized averages and affine distances are invariant under translation.
The affine slope stays fixed and the intercept shifts by its value at the
translation vector.
-/

public section

namespace SpontaneousStochasticity.Affine

open Homogenization Homogenization.Book MeasureTheory
open Algsuperdiff.Section4.Support
open scoped ENNReal

variable {d : ℕ}

theorem affine_origin_volume_toReal (k : ℤ) :
    (volume (openCubeSet (originCube d k))).toReal = ((3 : ℝ) ^ k) ^ d := by
  rw [volume_openCubeSet_eq_volume_cubeSet, volume_cubeSet_toReal,
    cubeVolume_eq_scaleFactor_pow, cubeScaleFactor_originCube]

theorem affine_origin_normalizedL2_eq_cubeLpNorm (k : ℤ) {f : Vec d → ℝ}
    (hf : MemLp f 2 (volume.restrict (openCubeSet (originCube d k)))) :
    normalizedL2On (openCubeSet (originCube d k)) f = cubeLpNorm (originCube d k) 2 f := by
  let Q := originCube d k
  let W := openCubeSet Q
  have hWtop : volume W ≠ ∞ := by
    rw [show W = openCubeSet Q from rfl, volume_openCubeSet_eq_volume_cubeSet]
    exact (volume_cubeSet_lt_top Q).ne
  have hWpos : 0 < volume W := by
    apply pos_iff_ne_zero.mpr
    intro hzero
    have hp : 0 < (volume W).toReal := by
      change 0 < (volume (openCubeSet (originCube d k))).toReal
      rw [affine_origin_volume_toReal]
      positivity
    simp only [hzero, ENNReal.toReal_zero, lt_self_iff_false] at hp
  rw [normalizedL2On_eq_toReal_eLpNorm_normalizedVolumeMeasureOn hWpos hWtop hf]
  have hμ : normalizedVolumeMeasureOn W = normalizedCubeMeasure Q := by
    rw [normalizedVolumeMeasureOn_def, normalizedCubeMeasure, cubeMeasure,
      volume_restrict_cubeSet_eq_volume_restrict_openCubeSet]
    rw [← ENNReal.ofReal_toReal hWtop, show (volume W).toReal = cubeVolume Q by
      rw [show W = openCubeSet Q from rfl, volume_openCubeSet_eq_volume_cubeSet, volume_cubeSet_toReal],
      ← ENNReal.ofReal_inv_of_pos (cubeVolume_pos Q)]
  rw [hμ]
  rfl

theorem affine_openCube_average (z : Vec d) (j : ℤ) (f : Vec d → ℝ) :
    volumeAverage (openCube z ((3 : ℝ) ^ j)) f =
      cubeAverage (originCube d j) (fun x => f (x + z)) := by
  rw [ZeroTraceNegativeNorm.openCube_eq_translateSet_originCube,
    Ch01.volumeAverage_translateSet_eq_comp_addRight]
  simp only [volumeAverage, cubeAverage, volume_openCubeSet_eq_volume_cubeSet,
    volume_cubeSet_toReal, setIntegral_cubeSet_eq_setIntegral_openCubeSet]

theorem affine_openCube_normalizedL2 (z : Vec d) (j : ℤ) (f : Vec d → ℝ) :
    normalizedL2On (openCube z ((3 : ℝ) ^ j)) f =
      normalizedL2On (openCubeSet (originCube d j)) (fun x => f (x + z)) := by
  unfold normalizedL2On
  rw [ZeroTraceNegativeNorm.openCube_eq_translateSet_originCube,
    Ch01.volumeAverage_translateSet_eq_comp_addRight]

theorem affine_openCube_distance (z : Vec d) (j : ℤ) (u : Vec d → ℝ)
    (c : ℝ) (g : Vec d) :
    affineDistOn (openCube z ((3 : ℝ) ^ j)) u c g =
      affineDistOn (openCubeSet (originCube d j)) (fun x => u (x + z))
        (c + vecDot g z) g := by
  unfold affineDistOn
  rw [affine_openCube_normalizedL2]
  congr 1
  funext x
  simp only [affineEval, vecDot_add_right]
  ring

private theorem affine_openCube_excess_raw (z : Vec d) (j : ℤ) (u : Vec d → ℝ) :
    affineExcessRaw (openCube z ((3 : ℝ) ^ j)) u =
      affineExcessRaw (openCubeSet (originCube d j)) (fun x => u (x + z)) := by
  unfold affineExcessRaw
  congr 1
  ext r
  constructor
  · rintro ⟨⟨c, g⟩, rfl⟩
    exact ⟨(c + vecDot g z, g), (affine_openCube_distance z j u c g).symm⟩
  · rintro ⟨⟨c, g⟩, rfl⟩
    refine ⟨(c - vecDot g z, g), ?_⟩
    change affineDistOn (openCube z ((3 : ℝ) ^ j)) u (c - vecDot g z) g =
      affineDistOn (openCubeSet (originCube d j)) (fun x => u (x + z)) c g
    rw [affine_openCube_distance, sub_add_cancel]

theorem affine_openCube_excess (z : Vec d) (j : ℤ) (u : Vec d → ℝ) :
    affineExcessScaled j (openCube z ((3 : ℝ) ^ j)) u =
      affineExcessScaled j (openCubeSet (originCube d j)) (fun x => u (x + z)) := by
  rw [affineExcessScaled, affineExcessScaled, affine_openCube_excess_raw]

theorem affine_openCube_minimizer {z : Vec d} {j : ℤ} {u : Vec d → ℝ}
    {c : ℝ} {g : Vec d} (h : IsAffineMinimizer (openCube z ((3 : ℝ) ^ j)) u c g) :
    IsAffineMinimizer (openCubeSet (originCube d j)) (fun x => u (x + z))
      (c + vecDot g z) g := by
  rwa [IsAffineMinimizer, affine_openCube_distance, affine_openCube_excess_raw] at h

end SpontaneousStochasticity.Affine
