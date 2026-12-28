module

public import SpontaneousStochasticity.Grad.SkewFieldFlux
public import Homogenization.CoarseGraining.Definitions

/-! # The microscopic bound has an integrable spatial average -/

public section

namespace SpontaneousStochasticity.Grad

open Homogenization Homogenization.Book.Ch02 Algsuperdiff.Frozen.Assumptions MeasureTheory

variable {d : ℕ} {gamma cstar : ℝ} {P : ProbabilityMeasure (ShellSequence d)}

/-- The square of the operator norm of the skew coefficient has an
integrable spatial average over each triadic open cube. -/
theorem integrable_skew_square_cube_average (hP : ShellLaw d gamma cstar P)
    {κ : ShellSequence d → Vec d → Mat d} {ρ : ℝ} (hκ : Blocks.IsStationarySkewField P κ ρ)
    (Q : Homogenization.TriadicCube d) :
    Integrable (fun ω => volumeAverage (openCubeSet Q)
      (fun x => matrixOperatorNorm (κ ω x) ^ 2)) P.toMeasure := by
  let U := openCubeSet Q
  let η := volumeMeasureOn U
  let : IsFiniteMeasure η := (isOpenBoundedConvexDomain_openCubeSet Q).isFiniteMeasure_restrict_volume
  have hK : MemLp (shellSkewOperator κ) 2 P.toMeasure := by
    simpa only [ENNReal.ofReal_ofNat] using memLp_shellSkewOperator hκ (p := 2) one_le_two
  have hm := memLp_shellRealization hK hP η
  have hi := (memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable).1 hm
  have hr : Integrable (fun z : ShellSequence d × Vec d => matrixOperatorNorm (κ z.1 z.2) ^ 2)
      (P.toMeasure.prod η) := by
    apply hi.congr
    refine Filter.Eventually.of_forall fun z => ?_
    change ‖shellSkewOperator κ (ShellField.translateSequence z.2 z.1)‖ ^ 2 = _
    rw [norm_shellSkewOperator_eq_matrixOperatorNorm]
    rw [show κ (ShellField.translateSequence z.2 z.1) 0 = κ z.1 z.2 by
      simpa only [zero_add] using hκ.2.2.2.1 z.2 z.1 (0 : Vec d)]
  exact hr.integral_prod_left.const_mul (volume U).toReal⁻¹

end SpontaneousStochasticity.Grad
