module

public import SpontaneousStochasticity.Grad.Realization
public import Homogenization.CoarseGraining.Definitions

/-! # Expected averages of stationary observables -/

public section

namespace SpontaneousStochasticity.Grad

open Homogenization MeasureTheory
open scoped ENNReal

variable {d : ℕ} {gamma cstar : ℝ} {P : ProbabilityMeasure (ShellSequence d)}

theorem shell_integrable_volumeAverage (hP : ShellLaw d gamma cstar P)
    {f : ShellSequence d → ℝ} (hi : Integrable f P.toMeasure) (Q : TriadicCube d) :
    Integrable (fun ω => volumeAverage (openCubeSet Q) (shellRealization f ω)) P.toMeasure := by
  let U := openCubeSet Q
  let η := volumeMeasureOn U
  let : IsFiniteMeasure η := (isOpenBoundedConvexDomain_openCubeSet Q).isFiniteMeasure_restrict_volume
  have hm := memLp_shellRealization (memLp_one_iff_integrable.mpr hi) hP η
  exact (memLp_one_iff_integrable.mp hm).integral_prod_left.const_mul (volume U).toReal⁻¹

theorem integral_shell_volumeAverage (hP : ShellLaw d gamma cstar P)
    {f : ShellSequence d → ℝ} (hi : Integrable f P.toMeasure) (Q : TriadicCube d) :
    (∫ ω, volumeAverage (openCubeSet Q) (shellRealization f ω) ∂P.toMeasure) =
      ∫ ω, f ω ∂P.toMeasure := by
  let U := openCubeSet Q
  let η := volumeMeasureOn U
  let : IsFiniteMeasure η := (isOpenBoundedConvexDomain_openCubeSet Q).isFiniteMeasure_restrict_volume
  let T := Function.uncurry (shellRealization (id : ShellSequence d → _))
  have hT : Measurable T := measurable_shellRealization measurable_id
  have hm := memLp_shellRealization (memLp_one_iff_integrable.mpr hi) hP η
  have hmap := map_shell_shift_prod hP η
  have hη : η Set.univ = volume U := Measure.restrict_apply_univ U
  have hiη : Integrable f (Measure.map T (P.toMeasure.prod η)) := by
    change Integrable f (Measure.map (Function.uncurry (shellRealization id)) (P.toMeasure.prod η))
    rw [hmap]
    exact hi.smul_measure (measure_ne_top η _)
  have hvol : (volume U).toReal ≠ 0 := by
    rw [show U = openCubeSet Q from rfl, volume_openCubeSet_toReal]
    exact (cubeVolume_pos Q).ne'
  change (∫ ω, (volume U).toReal⁻¹ * (∫ x, f (T (ω, x)) ∂η) ∂P.toMeasure) = _
  rw [integral_const_mul, ← integral_prod (fun p => f (T p)) (memLp_one_iff_integrable.mp hm),
    ← integral_map hT.aemeasurable hiη.aestronglyMeasurable]
  change (volume U).toReal⁻¹ * (∫ ω, f ω ∂Measure.map (Function.uncurry (shellRealization id))
    (P.toMeasure.prod η)) = _
  rw [hmap, hη, integral_smul_measure, smul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hvol, one_mul]

end SpontaneousStochasticity.Grad
