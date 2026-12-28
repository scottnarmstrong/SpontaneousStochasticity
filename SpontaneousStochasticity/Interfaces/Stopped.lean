module

public import SpontaneousStochasticity.Interfaces.Oplimit
public import SpontaneousStochasticity.Statements.Defs.StoppedPotentialProcess
public import Mathlib.Analysis.Distribution.TestFunction
public import Mathlib.Probability.Martingale.Basic

/-! # The discounted stopped tests determining the selected path law -/

public section

namespace SpontaneousStochasticity.Interfaces.Stopped

open Homogenization MarkovProcess MeasureTheory ProbabilityTheory
open Algsuperdiff.Frozen.Assumptions
open scoped Distributions
open Event Gridselect Oplimit

/-- The selected law is the unique law started at the given point satisfying all
the discounted stopped tests. -/
@[expose] def stoppedTestsStmt : Prop :=
  ∀ (d : ℕ) [NeZero d], ∀ (hd : 2 ≤ d) (gamma : ℝ)
    (hg : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32) (P : ProbabilityMeasure (ShellSequence d)),
    ∀ (cells : ℕ+ → Set (ShellSequence d)) (Acc Aop Astar Adiss : Set (ShellSequence d))
      (hA : Astar ⊆ OmegaReg d gamma) (L : Astar → Vec d → PathLaw d)
      (hsign : SignInvariant Astar),
      selectedOnEvent hd hg hA L →
      (∀ j : Astar, Markov.selectedCompactUniform hd hg ⟨j.1, hA j.2⟩ (L j)) →
      Closed.isClosedCubeEvent hd hg P Acc → Astar ⊆ Acc →
    ∀ (j : Astar), j.1 ∈ omegaCur gamma cells Aop Astar Adiss →
    ∀ (reverse : Bool) (x : Vec d),
      let signed : Astar :=
        if reverse then ⟨ShellField.negateSequence j.1, (hsign j.1).2 j.2⟩ else j
      let represents := fun (M : ℕ+) (lam : ℝ) (hlam : 0 < lam)
        (f : 𝓓(triadicCube d M, ℝ)) (u : C(Vec d, ℝ)) =>
          isZeroKilledResolvent hd hg ⟨signed.1, hA signed.2⟩ 0 (pow_pos zero_lt_three M.val)
            ⟨lam, hlam⟩ (Viscous.restrictCubeContinuous 0 ((3 : ℝ) ^ M.val) ⟨⇑f, f.continuous⟩) u
      (∀ (M : ℕ+), x ∈ (triadicCube d M : Set (Vec d)) →
        ∀ (lam : ℝ) (hlam : 0 < lam) (f : 𝓓(triadicCube d M, ℝ)),
          ∃! u, represents M lam hlam f u) ∧
      let Solves := fun law : PathLaw d =>
        law.toMeasure {w : ContinuousPath (Vec d) | w 0 = x} = 1 ∧
        ∀ (M : ℕ+), x ∈ (triadicCube d M : Set (Vec d)) →
          ∀ (lam : ℝ) (hlam : 0 < lam) (f : 𝓓(triadicCube d M, ℝ)) (u : C(Vec d, ℝ)),
            represents M lam hlam f u →
            Martingale (stoppedPotentialProcess (triadicCube d M) lam u ⟨⇑f, f.continuous⟩)
              ContinuousPath.canonicalFiltration law.toMeasure
      Solves (L signed x) ∧ ∀ law, Solves law → law = L signed x

end SpontaneousStochasticity.Interfaces.Stopped
