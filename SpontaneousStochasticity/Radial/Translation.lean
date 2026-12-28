module

public import SpontaneousStochasticity.Radial.DualNorm
public import Homogenization.Book.Ch03.ABK26.LocalCoarseGrainingDefinitions
import SpontaneousStochasticity.ZeroTraceNegativeNorm.CubeTransport
import Homogenization.Sobolev.PotentialSolenoidalCubeBridge

/-! # Physical translations of the radial comparison quantities -/

public section

namespace SpontaneousStochasticity.Radial

open Homogenization MeasureTheory FractionalNecas ZeroTraceNegativeNorm
open scoped ENNReal

/-- The two fractional duals use the same normalized tests after translation. -/
theorem radial_translate_duals {d : ℕ} (z : Vec d) (r : ℝ) (s : FractionalOrder)
    (F : Vec d → Vec d) :
    necasCubeMeanFreeDualENorm s z r F =
        necasCubeMeanFreeDualENorm s 0 r (fun x => F (x + z)) ∧
      necasCubeFullDualENorm s z r F =
        necasCubeFullDualENorm s 0 r (fun x => F (x + z)) := by
  have h : F ∘ necasCubeAffine z r = (fun x => F (x + z)) ∘ necasCubeAffine 0 r := by
    funext x
    simp only [Function.comp_apply, necas_cube_affine_apply, add_zero]
  simp only [necasCubeMeanFreeDualENorm, necasCubeFullDualENorm, h, and_self]

/-- The normalized measures used for the (H^s) seminorm transport in both
coordinates, while only the first coordinate is normalized. -/
theorem radial_translate_gagliardo_measure {d : ℕ} (z : Vec d) (k : ℤ) :
    MeasurePreserving (Prod.map (· + z) (· + z))
      (Gagliardo.gagliardoCubeMeasure (originCube d k))
      ((necasCubeMeasure z ((3 : ℝ) ^ k)).prod (volume.restrict (openCube z ((3 : ℝ) ^ k)))) := by
  let Q := originCube d k
  have h₁ := measurePreserving_add_openCube z k
  change MeasurePreserving (fun x : Vec d => x + z)
    (normalizedCubeMeasure Q) (necasCubeMeasure z ((3 : ℝ) ^ k)) at h₁
  have h₂ := measurePreserving_addRight_restrict_translateSet z (openCubeSet Q)
  rw [← openCube_eq_translateSet_originCube] at h₂
  have hQ : Gagliardo.gagliardoCubeMeasure Q =
      (normalizedCubeMeasure Q).prod (volume.restrict (openCubeSet Q)) := by
    rw [Gagliardo.gagliardoCubeMeasure, cubeMeasure, volume_restrict_cubeSet_eq_volume_restrict_openCubeSet]
  rw [hQ]
  exact ⟨h₁.measurable.prodMap h₂.measurable, by
    rw [← Measure.map_prod_map _ _ h₁.measurable h₂.measurable, h₁.map_eq, h₂.map_eq]⟩

/-- Moving a physical load to the centered frame preserves its Euclidean
Gagliardo kernel after translating both variables. -/
theorem radial_translate_gagliardo_kernel {d : ℕ} (z : Vec d) (s : FractionalOrder)
    (g : Vec d → Vec d) :
    cubeEuclideanWspKernel s FiniteLpExponent.two g ∘ Prod.map (· + z) (· + z) =
      cubeEuclideanWspKernel s FiniteLpExponent.two (fun x => g (x + z)) := by
  funext x
  simp only [Function.comp_apply, Prod.map_fst, Prod.map_snd, cubeEuclideanWspKernel_apply,
    euclideanDist, add_sub_add_right_eq_sub]

end SpontaneousStochasticity.Radial
