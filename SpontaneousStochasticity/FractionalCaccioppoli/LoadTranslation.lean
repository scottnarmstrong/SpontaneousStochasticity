module

public import SpontaneousStochasticity.Statements.Defs.OpenCube
public import Homogenization.Sobolev.Fractional.EuclideanWsp
import Homogenization.Book.Ch03.Definitions

/-! # The fractional load measure on a translated open cube -/

public section

namespace SpontaneousStochasticity.FractionalCaccioppoli

open Homogenization Homogenization.Book.Ch03 MeasureTheory
open scoped ENNReal

private theorem caccLoad_translateSet_origin {d : ℕ} (z : Vec d) (m : ℤ) :
    translateSet z (openCubeSet (originCube d m)) = openCube z ((3 : ℝ) ^ m) := by
  rw [← openCubeAtScale_zero_eq_openCubeSet_originCube, ← openCubeAtScale_eq_translateSet,
    openCubeAtScale_eq_pi_Ioo, show Real.rpow 3 (m : ℝ) = (3 : ℝ) ^ m from Real.rpow_intCast 3 m]
  rfl

/-- Translation preserves both the normalized (L^p) measure and the
fractional product measure, with normalized volume in its first slot. -/
theorem caccLoad_openCube_translate_measure {d : ℕ} (z : Vec d) (m : ℤ) :
    let U := openCube z ((3 : ℝ) ^ m)
    let μ := volume.restrict U
    let μn := ENNReal.ofReal ((volume U).toReal⁻¹) • μ
    MeasurePreserving (MeasurableEquiv.addRight z) (normalizedCubeMeasure (originCube d m)) μn ∧
      MeasurePreserving ((MeasurableEquiv.addRight z).prodCongr (MeasurableEquiv.addRight z))
        (Gagliardo.gagliardoCubeMeasure (originCube d m)) (μn.prod μ) := by
  intro U μ μn
  let Q := originCube d m
  let T := MeasurableEquiv.addRight z
  have hU : U = translateSet z (openCubeSet Q) := (caccLoad_translateSet_origin z m).symm
  have hM : MeasurePreserving T (cubeMeasure Q) μ := by
    change MeasurePreserving (fun y => y + z) (volume.restrict (cubeSet Q)) (volume.restrict U)
    rw [hU, volume_restrict_cubeSet_eq_volume_restrict_openCubeSet]
    exact measurePreserving_addRight_restrict_translateSet z (openCubeSet Q)
  have hc : ENNReal.ofReal ((volume U).toReal⁻¹) = ENNReal.ofReal ((cubeVolume Q)⁻¹) := by
    rw [hU, volume_translateSet_eq, volume_openCubeSet_toReal]
  have hN : MeasurePreserving T (normalizedCubeMeasure Q) μn := by
    refine ⟨T.measurable, ?_⟩
    change Measure.map T (ENNReal.ofReal ((cubeVolume Q)⁻¹) • cubeMeasure Q) =
      ENNReal.ofReal ((volume U).toReal⁻¹) • μ
    rw [Measure.map_smul _ T.measurable.aemeasurable, hc, hM.map_eq]
  let : SFinite (cubeMeasure Q) := by unfold cubeMeasure; infer_instance
  let : SFinite (normalizedCubeMeasure Q) := by unfold normalizedCubeMeasure; infer_instance
  exact ⟨hN, hN.prod hM⟩

/-- The Euclidean seminorm and its finite-energy membership agree exactly
with the normalized Gagliardo kernel on the physical open cube. -/
theorem caccLoad_openCube_translate {d : ℕ} (z : Vec d) (m : ℤ)
    (s : FractionalOrder) (p : FiniteLpExponent) (g : Vec d → Vec d) :
    let U := openCube z ((3 : ℝ) ^ m)
    let μ := volume.restrict U
    let μn := ENNReal.ofReal ((volume U).toReal⁻¹) • μ
    (MemLp (fun y => HilbertVec.ofVec (g (y + z))) p.exponent (normalizedCubeMeasure (originCube d m)) ↔
      MemLp (fun y => HilbertVec.ofVec (g y)) p.exponent μn) ∧
    (MemCubeEuclideanWsp (originCube d m) s p (fun y => g (y + z)) ↔
      MemLp (cubeEuclideanWspKernel s p g) p.exponent (μn.prod μ)) ∧
    cubeEuclideanWspESeminorm (originCube d m) s p (fun y => g (y + z)) =
      eLpNorm (cubeEuclideanWspKernel s p g) p.exponent (μn.prod μ) := by
  intro U μ μn
  let T := (MeasurableEquiv.addRight z).prodCongr (MeasurableEquiv.addRight z)
  obtain ⟨hN, hM⟩ := caccLoad_openCube_translate_measure z m
  have hk : cubeEuclideanWspKernel s p (fun y => g (y + z)) = cubeEuclideanWspKernel s p g ∘ T := by
    funext w
    change cubeEuclideanWspKernel s p (fun y => g (y + z)) w =
      cubeEuclideanWspKernel s p g (w.1 + z, w.2 + z)
    rw [cubeEuclideanWspKernel_apply, cubeEuclideanWspKernel_apply, euclideanDist_add_right]
  refine ⟨?_, ?_, ?_⟩
  · change MeasurePreserving (MeasurableEquiv.addRight z)
      (normalizedCubeMeasure (originCube d m)) μn at hN
    rw [← hN.map_eq]
    exact (MeasurableEquiv.memLp_map_measure_iff
      (g := fun y : Vec d => HilbertVec.ofVec (g y)) (MeasurableEquiv.addRight z)).symm
  · unfold MemCubeEuclideanWsp
    rw [hk, ← hM.map_eq, T.memLp_map_measure_iff]
  · unfold cubeEuclideanWspESeminorm
    rw [hk, ← hM.map_eq, T.measurableEmbedding.eLpNorm_map_measure]

end SpontaneousStochasticity.FractionalCaccioppoli
