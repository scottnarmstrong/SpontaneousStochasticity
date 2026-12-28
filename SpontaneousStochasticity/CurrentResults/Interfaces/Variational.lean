module

public import SpontaneousStochasticity.CurrentResults.Interfaces.Operators
public import SpontaneousStochasticity.Statements.Defs.CurrentRelaxation
public import SpontaneousStochasticity.Statements.Defs.HasSobolevNormLE
public import SpontaneousStochasticity.Statements.Defs.Yaglom.WholeL2
public import SpontaneousStochasticity.Statements.Defs.Yaglom.RightZero
public import Mathlib.Data.EReal.Basic

/-! # Relaxation at fixed load and the Sobolev estimate for all trials -/

@[expose] public section

namespace SpontaneousStochasticity.CurrentResults

open Filter Homogenization MeasureTheory TopologicalSpace Yaglom
open scoped Distributions ENNReal Topology

noncomputable section

open Interfaces.Closed Interfaces.Killedgraph

variable {d : ℕ} {γ : ℝ} {Q : Opens (Vec d)}

/-- Weak convergence of potential and source, without a bound on the energies. -/
def WeakTrialLimit (t : ℕ → DirichletTrial Q) (u w : ScalarL2 (Q : Set (Vec d))) : Prop :=
  ∀ h : ScalarL2 (Q : Set (Vec d)),
    Tendsto (fun n => inner ℝ h (potential (t n))) atTop (𝓝 (inner ℝ h u)) ∧
    Tendsto (fun n => inner ℝ h (t n).2.1.2) atTop (𝓝 (inner ℝ h w))

/-- The nonnegative supremum S of the residual quadratic functional.
Taking positive parts preserves the supremum since h = 0 is admissible. -/
def residualSup {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (lam : PosReal) (R : H →L[ℝ] H) (u w : H) : ℝ≥0∞ :=
  let q := u - R (lam.1 • u + w)
  let D := dissipationOperator lam R
  ⨆ h : H, ENNReal.ofReal (2 * inner ℝ q h - inner ℝ h (D h))

/-- The operator norm limits and the order interval for the limiting
quadratic form preceding Proposition 10.5. -/
def DissipationLimit [NeZero d] (hg : 0 < γ ∧ γ ≤ (1 : ℝ) / 32)
    (k : OmegaReg d γ) (M : ℕ+) (lam : PosReal)
    (R : ScalarL2 (triadicCube d M : Set (Vec d)) →L[ℝ]
      ScalarL2 (triadicCube d M : Set (Vec d))) : Prop :=
  let T := fun ν : PosReal => Smoothrate.smoothrateViscousOperator hg k 0 ((3 : ℝ) ^ M.val) ν lam
  let D := dissipationOperator lam R
  Tendsto T rightZero (𝓝 R) ∧ Tendsto (fun ν => dissipationOperator lam (T ν)) rightZero (𝓝 D) ∧
    ∀ h, 0 ≤ inner ℝ h (D h) ∧ inner ℝ h (D h) ≤ (4 * lam.1)⁻¹ * ‖h‖ ^ 2

/-- Steps 1 and 2 of Proposition 10.5. The residual supremum gives the weak
lower bound and is attained in the limit with the load fixed at every index. -/
def residualLimitsStmt : Prop :=
  OnSignedPaths fun d _ _ hg k _ _ => ∀ (M : ℕ+) (lam : PosReal),
    let Q := triadicCube d M
    let H := ScalarL2 (Q : Set (Vec d))
    ∃ R : H →L[ℝ] H,
      isStrongKilledResolventLimit hg k 0 ((3 : ℝ) ^ M.val) lam R ∧
      DissipationLimit hg k M lam R ∧
      ∀ (u w : H) (ν : ℕ → PosReal), Tendsto (fun n => (ν n).1) atTop (𝓝 0) →
        let p := lam.1 • u + w
        let S := residualSup lam R u w
        (∀ t : ℕ → DirichletTrial Q, WeakTrialLimit t u w →
          ENNReal.ofReal (lam.1⁻¹ * ‖p‖ ^ 2) + S ≤
            liminf (fun n => trialCost hg k lam (ν n) (t n)) atTop) ∧
        (S < ⊤ → ∃ (t : ℕ → DirichletTrial Q) (b : ℕ → HilbertVectorL2 (Q : Set (Vec d))),
          (∀ n, load lam (t n) = p ∧ HasResidual hg k (ν n) (t n) (b n)) ∧
          Tendsto (fun n => potential (t n)) atTop (𝓝 u) ∧
          Tendsto (fun n => (t n).2.1.2) atTop (𝓝 w) ∧
          Tendsto (fun n => ENNReal.ofReal (‖b n‖ ^ 2)) atTop (𝓝 S))

/-- The signed generator supremum over the full adjoint graph. -/
def generatorSup (L : Vec d → PathLaw d) (Q : Opens (Vec d))
    (u w : ScalarL2 (Q : Set (Vec d))) : EReal :=
  ⨆ (z : ScalarL2 (Q : Set (Vec d))) (y : ScalarL2 (Q : Set (Vec d))) (_ : AdjointValue L Q z y),
    ((inner ℝ z y - 2 * inner ℝ u y - 2 * inner ℝ w z : ℝ) : EReal)

/-- Proposition 10.5. The dual identity and gap include infinite relaxed
energy. Recovery at arbitrary prescribed positive viscosities fixes λv + w. -/
def relaxedEnergyStmt : Prop :=
  OnSignedPaths fun d _ _ hg k L _ => ∀ M : ℕ+,
    let Q := triadicCube d M
    let H := ScalarL2 (Q : Set (Vec d))
    ∀ u w : H,
      let Φ := currentRelaxation (Q := Q) hg k u w
      (Φ : EReal) = (inner ℝ u w : EReal) + ((1 / 2 : ℝ) : EReal) * generatorSup L Q u w ∧
      ∀ lam : PosReal,
        (∃ x : H, isKilledGraphResolvent L Q lam.1 (lam.1 • u + w) x ∧
          ((2 * lam.1 * ‖u - x‖ ^ 2 : ℝ) : EReal) ≤ (Φ : EReal) - (inner ℝ u w : EReal)) ∧
        ∀ ν : ℕ → PosReal, Tendsto (fun n => (ν n).1) atTop (𝓝 0) →
          let cost := ENNReal.ofReal (lam.1 * ‖u‖ ^ 2 + lam.1⁻¹ * ‖w‖ ^ 2) + 2 * Φ
          (∀ t : ℕ → DirichletTrial Q, WeakTrialLimit t u w →
            cost ≤ liminf (fun n => trialCost hg k lam (ν n) (t n)) atTop) ∧
          (Φ < ⊤ → ∃ t : ℕ → DirichletTrial Q,
            (∀ n, load lam (t n) = lam.1 • u + w) ∧
            Tendsto (fun n => potential (t n)) atTop (𝓝 u) ∧
            Tendsto (fun n => (t n).2.1.2) atTop (𝓝 w) ∧
            Tendsto (fun n => trialCost hg k lam (ν n) (t n)) atTop (𝓝 cost))

/-- The potential extended by zero to the whole space. -/
def extendedPotential (t : DirichletTrial Q) : Vec d → ℝ :=
  (Q : Set (Vec d)).indicator (⇑(potential t))

/-- The support function identity in Lemma 10.7. -/
def trialSupportStmt : Prop :=
  ∀ (d : ℕ) [NeZero d], 2 ≤ d →
  ∀ (γ : ℝ) (hg : 0 < γ ∧ γ ≤ (1 : ℝ) / 32) (k : OmegaReg d γ) (M : ℕ+) (ν : PosReal),
    let Q := triadicCube d M
    let one : PosReal := ⟨1, one_pos⟩
    let R := Smoothrate.smoothrateViscousOperator hg k 0 ((3 : ℝ) ^ M.val) ν one
    ∀ h : ScalarL2 (Q : Set (Vec d)),
      IsGreatest {x : ℝ | ∃ t : DirichletTrial Q, trialCost hg k one ν t ≤ 1 ∧
        x = inner ℝ h (potential t) ^ 2} (inner ℝ h (R h))

/-- Almost-sure estimates for all trials, with both signs on the same event. -/
def OnSignedTrials
    (F : ∀ (d : ℕ) (γ : ℝ), (0 < γ ∧ γ ≤ (1 : ℝ) / 32) → OmegaReg d γ → ℕ+ → Prop) : Prop :=
  ∀ d : ℕ, 2 ≤ d → ∀ c : ℝ, 0 < c →
  ∃ g : {x : ℝ // 0 < x ∧ x ≤ 1 / 32},
    ∀ (γ : ℝ) (h : 0 < γ ∧ γ ≤ g.1) (P : ProbabilityMeasure (ShellSequence d)),
    ShellLaw d γ c P →
    let hg := And.intro h.1 (h.2.trans g.2.2)
    ∃ E : Set (ShellSequence d), MeasurableSet E ∧ P.toMeasure E = 1 ∧ E ⊆ OmegaReg d γ ∧
      ∀ k : OmegaReg d γ, k.1 ∈ E → ∀ (rev : Bool) (M : ℕ+),
        F d γ hg (if rev then Gauge.negateOmegaReg k else k) M

/-- The coarse bound and the low-frequency dual estimate in Lemma 10.7. -/
def trialDualityStmt : Prop :=
  OnSignedTrials fun d γ hg k M => ∀ t : ℝ, 0 < t → t < 1 - γ / 2 →
    ∃ C κ : ℝ, 0 ≤ C ∧ 0 < κ ∧ ∀ (i : ℕ) (ν : PosReal),
      (2 : ℝ) ^ (-((i : ℤ) + 1)) ≤ ν.1 → ν.1 ≤ (2 : ℝ) ^ (-(i : ℤ)) →
      ∀ p : DirichletTrial (triadicCube d M), trialCost hg k ⟨1, one_pos⟩ ν p ≤ 1 →
        HasSobolevNormLE t (extendedPotential p) (C * (1 + (i : ℝ)) ^ 2) ∧
        ∀ (g : WholeL2 d) (A : ℝ), HasSobolevNormLE (-t) (⇑g) A →
          Integrable (fun x => g x * extendedPotential p x) ∧
          (∫ x, g x * extendedPotential p x) ^ 2 ≤ C * (A ^ 2 + ν.1 ^ κ * ‖g‖ ^ 2)

/-- Lemma 10.7. Every zero-trace trial has a viscosity-uniform Sobolev
estimate below 1 − γ/2, in terms of its potential, source and energy. -/
def uniformSobolevStmt : Prop :=
  OnSignedTrials fun d γ hg k M => ∀ s : ℝ, 0 < s → s < 1 - γ / 2 →
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ν : PosReal, ν.1 ≤ 1 →
      ∀ t : DirichletTrial (triadicCube d M),
        let E := currentEnergy hg k ν t.1.toH1Function t.2
        E < ⊤ ∧ HasSobolevNormLE s (extendedPotential t)
          (C * Real.sqrt (‖potential t‖ ^ 2 + ‖t.2.1.2‖ ^ 2 + E.toReal))

end

end SpontaneousStochasticity.CurrentResults
