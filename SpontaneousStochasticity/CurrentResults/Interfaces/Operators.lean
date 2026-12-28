module

public import SpontaneousStochasticity.Interfaces.Killedgraph
public import SpontaneousStochasticity.Statements.Defs.Yaglom.PosReal
public import SpontaneousStochasticity.Statements.Defs.IsInviscidLimitFamily
public import SpontaneousStochasticity.Statements.Defs.ShellLaw
public import SpontaneousStochasticity.Viscous.Assembly.Law
public import SpontaneousStochasticity.Statements.Defs.DirichletTrial
public import SpontaneousStochasticity.Statements.Defs.CurrentEnergy
public import SpontaneousStochasticity.Smoothrate.ViscousOperator
public import SpontaneousStochasticity.Resolvent.Killed.Variational

/-! # The killed generator and the coordinates of a trial -/

@[expose] public section

namespace SpontaneousStochasticity.CurrentResults

open Filter Homogenization MeasureTheory TopologicalSpace Yaglom
open scoped Distributions ENNReal Topology

noncomputable section

open Algsuperdiff.Frozen.Assumptions DivergenceFormProcess.Form ZeroTraceSobolev
open Interfaces.Killedgraph Interfaces.Closed

/-- Almost surely for the two laws of opposite streams, on a single signed event.
The positive-viscosity family is the canonical one. -/
def OnSignedPaths
    (F : ∀ (d : ℕ) [NeZero d] (γ : ℝ), (0 < γ ∧ γ ≤ (1 : ℝ) / 32) →
      OmegaReg d γ → (Vec d → PathLaw d) → (Vec d → PathLaw d) → Prop) : Prop :=
  ∀ (d : ℕ) [NeZero d] (hd : 2 ≤ d) (c : ℝ), 0 < c →
    ∃ g : {x : ℝ // 0 < x ∧ x ≤ 1 / 32},
    ∀ (γ : ℝ) (h : 0 < γ ∧ γ ≤ g.1) (P : ProbabilityMeasure (ShellSequence d)),
    ShellLaw d γ c P →
    let hg := And.intro h.1 (h.2.trans g.2.2)
    ∀ (A : Set (ShellSequence d)) (hA : A ⊆ OmegaReg d γ) (L : A → Vec d → PathLaw d)
      (hL : IsInviscidLimitFamily P (Viscous.livePathLawFor hd hg) A hA L),
    ∃ B : Set (ShellSequence d), B ⊆ A ∧ SignInvariant B ∧ MeasurableSet B ∧ P.toMeasure B = 1 ∧
      ∀ j : A, j.1 ∈ B →
        F d γ hg ⟨j.1, hA j.2⟩ (L j) (L ⟨ShellField.negateSequence j.1, (hL.1 j.1).2 j.2⟩)

variable {d : ℕ} {γ : ℝ}

/-- The full graph of the Hilbert adjoint, tested on every pair in the generator graph. -/
def AdjointValue (L : Vec d → PathLaw d) (Q : Opens (Vec d))
    (z y : ScalarL2 (Q : Set (Vec d))) : Prop :=
  ∀ x v, HasPathGeneratorValue L Q x v → inner ℝ z v = inner ℝ y x

/-- Lemma 10.3. Strong continuity and contraction for both killed laws, both
resolvent identities and equality of the reversed generator with the adjoint. -/
def killedSemigroupStmt : Prop :=
  OnSignedPaths fun d _ _ hg k L Lr => ∀ M : ℕ+,
    let Q := triadicCube d M
    let H := ScalarL2 (Q : Set (Vec d))
    (∃! S, isKilledL2Semigroup L Q S) ∧ (∃! S, isKilledL2Semigroup Lr Q S) ∧
    (∀ lam : PosReal, ∃ R : H →L[ℝ] H,
      isStrongKilledResolventLimit hg k 0 ((3 : ℝ) ^ M.val) lam R ∧
      isStrongKilledResolventLimit hg (Gauge.negateOmegaReg k) 0 ((3 : ℝ) ^ M.val) lam R.adjoint ∧
      (∀ f u, isKilledGraphResolvent L Q lam.1 f u ↔ u = R f) ∧
      (∀ f u, isKilledGraphResolvent Lr Q lam.1 f u ↔ u = R.adjoint f)) ∧
    ∀ z y, HasPathGeneratorValue Lr Q z y ↔ AdjointValue L Q z y

/-- The dissipative part D of the resolvent at discount λ. -/
def dissipationOperator {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (lam : PosReal) (R : H →L[ℝ] H) : H →L[ℝ] H :=
  (1 / 2 : ℝ) • (R + R.adjoint) - lam.1 • R.comp R.adjoint

variable {Q : Opens (Vec d)}

/-- The potential of a trial in scalar L². -/
def potential (t : DirichletTrial Q) := t.1.toH1Function.toScalarL2

/-- The load λv − div j. -/
def load (lam : PosReal) (t : DirichletTrial Q) := lam.1 • potential t + t.2.1.2

/-- The unhalved sum of both mass terms and the energy. -/
def trialCost (hg : 0 < γ ∧ γ ≤ (1 : ℝ) / 32) (k : OmegaReg d γ)
    (lam ν : PosReal) (t : DirichletTrial Q) : ℝ≥0∞ :=
  ENNReal.ofReal (lam.1 * ‖potential t‖ ^ 2 + lam.1⁻¹ * ‖t.2.1.2‖ ^ 2) +
    currentEnergy hg k ν t.1.toH1Function t.2

/-- Equality in vector L² of j with (νI + k̃)∇v + √ν b. -/
def HasResidual (hg : 0 < γ ∧ γ ≤ (1 : ℝ) / 32) (k : OmegaReg d γ)
    (ν : PosReal) (t : DirichletTrial Q) (b : HilbertVectorL2 (Q : Set (Vec d))) : Prop :=
  ∀ᵐ x ∂volume.restrict (Q : Set (Vec d)), t.2.1.1 x =
    HilbertVec.ofVec (matVecMul (ν.1 • (1 : Mat d) + anchoredStream hg k x)
      (t.1.toH1Function.grad x)) + Real.sqrt ν.1 • b x

/-- Lemma 10.4. The divergence-load solution, the two directions of the
parametrization, the exact cost and the sharp positive operator bound.
The regular sample ranges over both signs. -/
def loadsResidualsStmt : Prop :=
  ∀ (d : ℕ) [NeZero d], 2 ≤ d →
  ∀ (γ : ℝ) (hg : 0 < γ ∧ γ ≤ (1 : ℝ) / 32) (k : OmegaReg d γ)
    (M : ℕ+) (lam ν : PosReal),
    let Q := triadicCube d M
    let U := (Q : Set (Vec d))
    let H := ScalarL2 U
    let V := HilbertVectorL2 U
    let r := (3 : ℝ) ^ M.val
    let R : H →L[ℝ] H := Smoothrate.smoothrateViscousOperator hg k 0 r ν lam
    let D := dissipationOperator lam R
    ∃ T : V →L[ℝ] H,
      (∀ b : V, ∃ z : ZeroTraceSobolev U, toL2 z = T b ∧
        ∀ φ : ZeroTraceSobolev U, lam.1 * inner ℝ (toL2 z) (toL2 φ) +
          coefficientPairing (fun x => ν.1 • (1 : Mat d) + anchoredStream hg k x)
            U (gradient z) (gradient φ) = -Real.sqrt ν.1 * inner ℝ b (gradient φ)) ∧
      (∀ t : DirichletTrial Q, ∃! b : V, HasResidual hg k ν t b) ∧
      (∀ (t : DirichletTrial Q) (b : V), HasResidual hg k ν t b →
        potential t = R (load lam t) + T b ∧
        trialCost hg k lam ν t = ENNReal.ofReal (lam.1⁻¹ * ‖load lam t‖ ^ 2 + ‖b‖ ^ 2)) ∧
      (∀ (p : H) (b : V), ∃ t : DirichletTrial Q,
        load lam t = p ∧ HasResidual hg k ν t b ∧ potential t = R p + T b) ∧
      (∀ h : H, let y := Resolvent.killedResolvent hg (Gauge.negateOmegaReg k)
                            0 r ν.2 lam.2.le h
                toL2 y = R.adjoint h ∧ T.adjoint h = (-Real.sqrt ν.1) • gradient y) ∧
      T.comp T.adjoint = D ∧
      ∀ h : H, 0 ≤ inner ℝ h (D h) ∧ inner ℝ h (D h) ≤ (4 * lam.1)⁻¹ * ‖h‖ ^ 2

end

end SpontaneousStochasticity.CurrentResults
