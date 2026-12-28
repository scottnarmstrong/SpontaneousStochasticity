module

public import SpontaneousStochasticity.Interfaces.Oplimit
public import SpontaneousStochasticity.Statements.Defs.HasPathGeneratorValue
public import SpontaneousStochasticity.Statements.Defs.IsEqualityCasePotential
public import MarkovProcess.Path.ExitTime

/-! # The killed kernel, its Laplace resolvent, and its generator graph -/

public section

namespace SpontaneousStochasticity.Interfaces.Killedgraph

open Filter Homogenization MarkovProcess MeasureTheory ProbabilityTheory TopologicalSpace
open scoped ENNReal NNReal Topology
open Algsuperdiff.Frozen.Assumptions
open Event Gridselect Oplimit

/-- The shifted generator resolvent. The same graph relation at shift one is
used for both cubes and the whole space. -/
@[expose] def isKilledGraphResolvent {d : ℕ} (L : Vec d → PathLaw d) (G : Opens (Vec d))
    (lam : ℝ) (f u : ScalarL2 (G : Set (Vec d))) : Prop :=
  HasPathGeneratorValue L G u (lam • u - f)

/-- The extension of the killed kernel to a strongly continuous contraction semigroup. -/
@[expose] def isKilledL2Semigroup {d : ℕ} (L : Vec d → PathLaw d) (Q : Opens (Vec d))
    (S : ℝ≥0 → ScalarL2 (Q : Set (Vec d)) →L[ℝ] ScalarL2 (Q : Set (Vec d))) : Prop :=
  S 0 = 1 ∧
  (∀ t s, S (t + s) = (S t).comp (S s)) ∧
  (∀ t, ‖S t‖ ≤ 1) ∧
  ∀ f, Continuous (fun t => S t f) ∧ IsL2PathOrbit L Q f (fun t => S t f)

/-- The extension is uniquely determined by the bounded Borel killed kernel on the
current event. -/
@[expose] def killedL2SemigroupExistsUniqueStmt : Prop :=
  ∀ (d : ℕ) (hd : 2 ≤ d) (gamma : ℝ) (hg : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32),
  ∀ (cells : ℕ+ → Set (ShellSequence d)) (Aop Astar Adiss : Set (ShellSequence d))
    (hA : Astar ⊆ OmegaReg d gamma) (L : Astar → Vec d → PathLaw d)
    (hsign : SignInvariant Astar),
      selectedOnEvent hd hg hA L →
      (∀ j : Astar, Markov.selectedCompactUniform hd hg ⟨j.1, hA j.2⟩ (L j)) →
  ∀ (j : Astar), j.1 ∈ omegaCur gamma cells Aop Astar Adiss →
  ∀ (reverse : Bool) (M : ℕ+),
    let signed : Astar :=
      if reverse then ⟨ShellField.negateSequence j.1, (hsign j.1).2 j.2⟩ else j
    ∃! S, isKilledL2Semigroup (L signed) (triadicCube d M) S

/-- Exit is a stopping time and the killed observable is Borel. -/
@[expose] def killedGraphExitMeasurableStmt : Prop := by
  classical
  exact
    ∀ (d : ℕ) (M : ℕ+),
      let Q : Set (Vec d) := triadicCube d M
      IsStoppingTime (ContinuousPath.canonicalFiltration (alpha := Vec d))
        (ContinuousPath.exitTimeTop Q) ∧
      ∀ (t : ℝ≥0) (f : Vec d → ℝ), Measurable f → (∃ b : ℝ, ∀ x, ‖f x‖ ≤ b) →
        (∀ x ∉ Q, f x = 0) →
        Measurable (fun w : ContinuousPath (Vec d) =>
          if (t : ℝ≥0∞) < ContinuousPath.exitTime Q w then f (w t) else 0)

/-- The killed and unkilled expectations of bounded Borel functions give Borel
functions of the starting point. -/
@[expose] noncomputable def killedGraphSemigroupStmt : Prop := by
  classical
  exact
    ∀ (d : ℕ) (hd : 2 ≤ d) (gamma : ℝ) (hg : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32),
    ∀ (cells : ℕ+ → Set (ShellSequence d)) (Aop Astar Adiss : Set (ShellSequence d))
      (hA : Astar ⊆ OmegaReg d gamma) (L : Astar → Vec d → PathLaw d)
      (hsign : SignInvariant Astar),
      selectedOnEvent hd hg hA L →
      (∀ j : Astar, Markov.selectedCompactUniform hd hg ⟨j.1, hA j.2⟩ (L j)) →
    ∀ (j : Astar), j.1 ∈ omegaCur gamma cells Aop Astar Adiss →
    ∀ (reverse : Bool),
      let signed : Astar :=
        if reverse then ⟨ShellField.negateSequence j.1, (hsign j.1).2 j.2⟩ else j
    ∀ (M : ℕ+) (t : ℝ≥0) (f : Vec d → ℝ), Measurable f → (∃ b : ℝ, ∀ x, ‖f x‖ ≤ b) →
      let Q := triadicCube d M
      let U : Set (Vec d) := Q
      ∃ (hf : ∀ x, Integrable (fun w => U.indicator f (w t))
          ((L signed x).toMeasure.restrict {w | (t : ℝ≥0∞) < ContinuousPath.exitTime U w}))
        (hg : ∀ x, Integrable (fun w => f (w t))
          ((L signed x).toMeasure.restrict
            {w | (t : ℝ≥0∞) < ContinuousPath.exitTime (Set.univ : Set (Vec d)) w})),
        Measurable (fun x => pathTransition (L signed) Q t (U.indicator f) x (hf x)) ∧
        Measurable (fun x => pathTransition (L signed) ⊤ t f x (hg x))

/-- The L² Laplace operator is the Dirichlet limit and inverts the shifted killed
generator. -/
@[expose] def killedGraphResolventStmt : Prop :=
  ∀ (d : ℕ) [NeZero d], ∀ (hd : 2 ≤ d) (gamma : ℝ) (hg : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32)
    (P : ProbabilityMeasure (ShellSequence d)),
    ∀ (cells : ℕ+ → Set (ShellSequence d)) (Acc Aop Astar Adiss : Set (ShellSequence d))
      (hA : Astar ⊆ OmegaReg d gamma) (L : Astar → Vec d → PathLaw d)
      (hsign : SignInvariant Astar),
      selectedOnEvent hd hg hA L →
      (∀ j : Astar, Markov.selectedCompactUniform hd hg ⟨j.1, hA j.2⟩ (L j)) →
      Closed.isClosedCubeEvent hd hg P Acc → Astar ⊆ Acc →
    ∀ (j : Astar), j.1 ∈ omegaCur gamma cells Aop Astar Adiss →
    ∀ (reverse : Bool),
      let signed : Astar :=
        if reverse then ⟨ShellField.negateSequence j.1, (hsign j.1).2 j.2⟩ else j
    ∀ (M : ℕ+),
      let Q := triadicCube d M
      let H := ScalarL2 (Q : Set (Vec d))
      ∀ (lam : ℝ) (hlam : 0 < lam) (R : H →L[ℝ] H),
        Closed.isStrongKilledResolventLimit hg ⟨signed.1, hA signed.2⟩ 0
          ((3 : ℝ) ^ M.val) ⟨lam, hlam⟩ R →
        (∀ (f u : C(Vec d, ℝ)), HasCompactSupport f →
          tsupport (⇑f) ⊆ (Q : Set (Vec d)) →
          isZeroKilledResolvent hd hg ⟨signed.1, hA signed.2⟩ 0 (pow_pos zero_lt_three M.val)
            ⟨lam, hlam⟩ (Viscous.restrictCubeContinuous 0 ((3 : ℝ) ^ M.val) f) u →
          ∀ x ∈ (Q : Set (Vec d)),
            u x = ∫ t in Set.Ici (0 : ℝ), Real.exp (-lam * t) *
              (∫ w in {w : ContinuousPath (Vec d) |
                ENNReal.ofReal t < ContinuousPath.exitTime (Q : Set (Vec d)) w},
                f (w t.toNNReal) ∂(L signed x).toMeasure)) ∧
        ‖R‖ ≤ lam⁻¹ ∧
        (∀ (S : ℝ≥0 → H →L[ℝ] H), isKilledL2Semigroup (L signed) Q S →
          ∀ f : H,
            let g := fun t : ℝ => Real.exp (-lam * t) • S t.toNNReal f
            IntegrableOn g (Set.Ici 0) ∧ (∫ t in Set.Ici 0, g t) = R f) ∧
        ∀ f u : H, isKilledGraphResolvent (L signed) Q lam f u ↔ u = R f

/-- The equality case is the graph of the negative killed generator. -/
@[expose] def killedGraphStmt : Prop :=
  ∀ (d : ℕ) [NeZero d], ∀ (hd : 2 ≤ d) (gamma : ℝ) (hg : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32)
    (P : ProbabilityMeasure (ShellSequence d)),
    ∀ (cells : ℕ+ → Set (ShellSequence d)) (Acc Aop Astar Adiss : Set (ShellSequence d))
      (hA : Astar ⊆ OmegaReg d gamma) (L : Astar → Vec d → PathLaw d)
      (hsign : SignInvariant Astar),
      selectedOnEvent hd hg hA L →
      (∀ j : Astar, Markov.selectedCompactUniform hd hg ⟨j.1, hA j.2⟩ (L j)) →
      Closed.isClosedCubeEvent hd hg P Acc → Astar ⊆ Acc →
    ∀ (j : Astar), j.1 ∈ omegaCur gamma cells Aop Astar Adiss →
    ∀ (reverse : Bool),
      let signed : Astar :=
        if reverse then ⟨ShellField.negateSequence j.1, (hsign j.1).2 j.2⟩ else j
    ∀ (M : ℕ+) (u w : ScalarL2 (triadicCube d M : Set (Vec d))),
      IsEqualityCasePotential hg ⟨signed.1, hA signed.2⟩ u w ↔
        HasPathGeneratorValue (L signed) (triadicCube d M) u (-w)

end SpontaneousStochasticity.Interfaces.Killedgraph
