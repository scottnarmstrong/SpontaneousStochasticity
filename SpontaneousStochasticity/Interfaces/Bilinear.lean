module

public import SpontaneousStochasticity.Interfaces.Common
public import SpontaneousStochasticity.Interfaces.Iterate

/-! # Interfaces for the annealed resolvent pairing rate -/

public section

namespace SpontaneousStochasticity.Interfaces.Bilinear

open Algsuperdiff.Frozen.Assumptions Homogenization MeasureTheory Resolvent
open DivergenceFormProcess.Form.ZeroTraceSobolev
open scoped ENNReal

/-- The forward resolvent and its matched gradient term satisfy the annealed rate with one
constant. -/
@[expose] def rateIIStmt : Prop :=
  ∀ (d : ℕ) (cstar : ℝ) (hd : 2 ≤ d), 0 < cstar →
    letI : NeZero d := ⟨Nat.ne_of_gt (lt_of_lt_of_le Nat.zero_lt_two hd)⟩
    ∃ kappa : ℝ, Common.isResolventRateExponent d cstar kappa

/-- The sensitivity and resolvent clauses of the rate proposition, in that
order. -/
@[expose] def rateStmt : Prop := Iterate.rateIStmt ∧ rateIIStmt

end SpontaneousStochasticity.Interfaces.Bilinear
