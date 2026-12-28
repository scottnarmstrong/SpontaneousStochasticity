module

public import SpontaneousStochasticity.Radial.Mollifier
public import SpontaneousStochasticity.Radial.Translation
public import SpontaneousStochasticity.ZeroTraceNegativeNorm.CubeTransport
public import Mathlib.Analysis.Convolution
import Mathlib.Analysis.Calculus.FDeriv.Add

/-! # Translation of the mollified field and its local norms -/

public section

namespace SpontaneousStochasticity.Radial

open Homogenization MeasureTheory FractionalNecas ZeroTraceNegativeNorm
open scoped ENNReal Convolution

/-- The probability-normalized L² norm is unchanged by moving the center. -/
theorem radial_translate_l2 {d : ℕ} {E : Type*} [TopologicalSpace E] [ContinuousENorm E]
    (z : Vec d) (k : ℤ) (f : Vec d → E) :
    eLpNorm (fun x => f (x + z)) 2 (normalizedCubeMeasure (originCube d k)) =
      eLpNorm f 2 (necasCubeMeasure z ((3 : ℝ) ^ k)) := by
  rw [← (measurePreserving_add_openCube z k).map_eq]
  exact ((MeasurableEquiv.addRight z).measurableEmbedding.eLpNorm_map_measure (g := f) (p := 2)).symm

/-- The zero-extended mollification commutes with moving the cube to the
origin, pointwise on the ambient space. -/
theorem radial_translate_mollification {d : ℕ} (z : Vec d) (m k : ℤ)
    (ζ : Vec d → ℝ) (w : Vec d → ℝ) :
    let L := ContinuousLinearMap.lsmul ℝ ℝ
    let M := radialMollifier ζ m ⋆[L, volume] (openCube z ((3 : ℝ) ^ k)).indicator w
    let M₀ := radialMollifier ζ m ⋆[L, volume]
      (openCubeSet (originCube d k)).indicator (fun x => w (x + z))
    (fun x => M (x + z)) = M₀ := by
  intro L M M₀
  funext x
  change (∫ y, L (radialMollifier ζ m y) ((openCube z ((3 : ℝ) ^ k)).indicator w (x + z - y))) =
    ∫ y, L (radialMollifier ζ m y) ((openCubeSet (originCube d k)).indicator (fun x => w (x + z)) (x - y))
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun y => by
    dsimp only
    rw [add_sub_right_comm]
    have he : x - y + z ∈ openCube z ((3 : ℝ) ^ k) ↔ x - y ∈ openCubeSet (originCube d k) := by
      rw [openCube_eq_translateSet_originCube, mem_translateSet_iff_sub_mem, add_sub_cancel_right]
    by_cases h : x - y ∈ openCubeSet (originCube d k)
    · rw [Set.indicator_of_mem h, Set.indicator_of_mem (he.mpr h)]
    · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem (he.not.mpr h)]

/-- The derivative of the translated mollified potential is the translate
of its derivative. -/
theorem radial_translate_mollification_fderiv {d : ℕ} (z : Vec d) (m k : ℤ)
    (ζ : Vec d → ℝ) (w : Vec d → ℝ) (x : Vec d) :
    let L := ContinuousLinearMap.lsmul ℝ ℝ
    let M := radialMollifier ζ m ⋆[L, volume] (openCube z ((3 : ℝ) ^ k)).indicator w
    let M₀ := radialMollifier ζ m ⋆[L, volume]
      (openCubeSet (originCube d k)).indicator (fun x => w (x + z))
    fderiv ℝ M₀ x = fderiv ℝ M (x + z) := by
  intro L M M₀
  have h : (fun x => M (x + z)) = M₀ := radial_translate_mollification z m k ζ w
  rw [← h]
  exact fderiv_comp_add_right z

end SpontaneousStochasticity.Radial
