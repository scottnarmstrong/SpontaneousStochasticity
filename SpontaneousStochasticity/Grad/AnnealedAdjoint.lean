module

public import SpontaneousStochasticity.Grad.AdjointField
public import SpontaneousStochasticity.Grad.SkewCoefficientLaw
import SpontaneousStochasticity.Grad.SkewCoefficientSymmetry
import Homogenization.Probability.RegCoeffField.Endomorphisms

/-! # The law of the adjoint coefficient -/

public section

namespace SpontaneousStochasticity.Grad

open Homogenization MeasureTheory

variable {d : ℕ} {P : ProbabilityMeasure (ShellSequence d)}

/-- In the constant-viscosity class, taking the coefficient adjoint
amounts to negating the skew part and preserves the whole field law. -/
theorem shellSkewCoeffLaw_neg_eq (ν : ℝ)
    {κ : ShellSequence d → Vec d → Mat d} {ρ : ℝ}
    (hκ : Blocks.IsStationarySkewField P κ ρ) :
    shellSkewCoeffLaw P ν (stationarySkewField_neg hκ) = shellSkewCoeffLaw P ν hκ := by
  let f (ω : ShellSequence d) := skewRegCoeff ν (shellSkewContinuous hκ.2.1 ω)
  let g (ω : ShellSequence d) := skewRegCoeff ν
    (shellSkewContinuous (stationarySkewField_neg hκ).2.1 ω)
  have hf : Measurable f := (measurable_skewRegCoeff ν).comp (measurable_shellSkewContinuous hκ)
  have he : g = adjointReg ∘ f := by
    funext ω
    apply RegCoeffField.ext
    intro x
    change ν • (1 : Mat d) + -κ ω x = (ν • (1 : Mat d) + κ ω x).transpose
    rw [Matrix.transpose_add, Matrix.transpose_smul, Matrix.transpose_one, hκ.2.2.1]
  change Measure.map g P.toMeasure = Measure.map f P.toMeasure
  rw [he, ← Measure.map_map measurable_adjointReg hf]
  exact shellSkewCoeffLaw_adjoint ν hκ

end SpontaneousStochasticity.Grad
