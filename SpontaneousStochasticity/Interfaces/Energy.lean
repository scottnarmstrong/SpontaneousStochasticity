module

public import SpontaneousStochasticity.Interfaces.Common

/-! # The energy interface for the three signed block coefficients -/

public section

namespace SpontaneousStochasticity.Interfaces.Energy

open Algsuperdiff.Section4.Support Homogenization MeasureTheory
open scoped ENNReal

export Common (IsActiveEnergyBlock blockSkewChoices blockNormalizedEnergy blockGradientRealization)

/-- The local H¹ representative of a stationary potential, characterized by
its gradient on the cube. -/
@[expose] def isBlockPotentialOn {d : ℕ} {P : ProbabilityMeasure (ShellSequence d)}
    {Q : Set (Vec d)} (e : Vec d) (F : Lp (HilbertVec d) 2 P.toMeasure)
    (ω : ShellSequence d) (u : H1Function Q) : Prop :=
  u.grad =ᵐ[volume.restrict Q] blockGradientRealization e F ω

/-- The sum of the forward and adjoint order-64 energy norms on every
intermediate cube. -/
@[expose] def blockEnergyStmt : Prop :=
  ∀ (d : ℕ) (cstar : ℝ), 2 ≤ d → 0 < cstar →
    ∃ cH K1 : ℝ, Common.isOmissionBlockEnergyConstants d cstar cH K1

end SpontaneousStochasticity.Interfaces.Energy
