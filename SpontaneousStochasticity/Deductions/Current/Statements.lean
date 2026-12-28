module

public import SpontaneousStochasticity.CurrentResults.Interfaces.Variational
public import SpontaneousStochasticity.Statements.Defs.IsEqualityCasePotential
public import SpontaneousStochasticity.Statements.Defs.IsBoundedEnergyTrialSequence
public import SpontaneousStochasticity.Interfaces.Current

/-! # Current and generator statements on the common signed event -/

@[expose] public section

namespace SpontaneousStochasticity.Deductions.Current

open CurrentResults Homogenization MeasureTheory TopologicalSpace Yaglom Interfaces.Closed
open Filter
open scoped Topology
open scoped Distributions ENNReal

/-- Proposition 2.15(iii). Equality means that the discounted load gives the potential. -/
def equalityOnPathsStmt : Prop :=
  OnSignedPaths fun d _ _ hg k _ _ => ∀ (M : ℕ+) (lam : PosReal),
    let Q := triadicCube d M
    let H := ScalarL2 (Q : Set (Vec d))
    ∀ R : H →L[ℝ] H, isStrongKilledResolventLimit hg k 0 ((3 : ℝ) ^ M.val) lam R →
      ∀ u w : H, IsEqualityCasePotential (Q := Q) hg k u w ↔ u = R (lam.1 • u + w)

/-- Lemma 10.6. Equality identifies the negative of the source as the generator value. -/
def graphOnPathsStmt : Prop :=
  OnSignedPaths fun d _ _ hg k L _ => ∀ M : ℕ+,
    let Q := triadicCube d M
    ∀ u w : ScalarL2 (Q : Set (Vec d)),
      IsEqualityCasePotential (Q := Q) hg k u w ↔ HasPathGeneratorValue L Q u (-w)

/-- Proposition 2.15(i). Bounded-energy sequences have an intrinsic distributional limit. -/
def currentOnPathsStmt : Prop :=
  OnSignedPaths fun d _ _ hg k _ _ => ∀ M : ℕ+,
    let Q := triadicCube d M
    ∀ (u w : ScalarL2 (Q : Set (Vec d))) nu trial,
      IsBoundedEnergyTrialSequence hg k u w nu trial →
      ∃ J, Interfaces.Current.isLimitCurrent hg k u J ∧ IsCurrentLimit trial J

/-- Proposition 2.15(i) on the same event for all loads and test sequences. -/
def currentsOnPathsStmt : Prop :=
  OnSignedPaths fun d _ _ hg k _ _ => ∀ (M : ℕ+) (lam : PosReal),
    let Q := triadicCube d M
    ∀ (u w : ScalarL2 (Q : Set (Vec d))) (nu : ℕ → PosReal) (trial : ℕ → DirichletTrial Q),
      Tendsto (fun n => (nu n).1) atTop (𝓝 0) →
      WeakTrialLimit trial u w →
      ENNReal.ofReal (lam.1 * ‖u‖ ^ 2 + lam.1⁻¹ * ‖w‖ ^ 2) + 2 * currentRelaxation hg k u w ≤
        liminf (fun n => trialCost hg k lam (nu n) (trial n)) atTop ∧
      (IsBoundedEnergyTrialSequence hg k u w nu trial →
        ∃ J, Interfaces.Current.isLimitCurrent hg k u J ∧ IsCurrentLimit trial J)

end SpontaneousStochasticity.Deductions.Current
