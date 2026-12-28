module

public import SpontaneousStochasticity.Statements.Defs.IsL2PathOrbit

public section

set_option autoImplicit false

namespace SpontaneousStochasticity

open Homogenization MeasureTheory
open scoped NNReal

/-- The energy lost at time `T` by the whole-space path orbit of the datum. -/
@[expose] noncomputable def HasPathEnergyLoss {d : ℕ} (L : Vec d → PathLaw d)
    (T : ℝ≥0) (theta0 : Lp ℝ 2 (volume.restrict (Set.univ : Set (Vec d))))
    (loss : ℝ) : Prop :=
  ∃ orbit, IsL2PathOrbit L ⊤ theta0 orbit ∧ loss = ‖theta0‖ ^ 2 - ‖orbit T‖ ^ 2

end SpontaneousStochasticity
