module

public import SpontaneousStochasticity.Interfaces.Oplimit
public import SpontaneousStochasticity.Statements.Defs.IsEqualityCasePotential
public import SpontaneousStochasticity.Statements.Defs.IsCurrentLimit
public import SpontaneousStochasticity.Statements.Defs.IsBoundedEnergyTrialSequence
public import Mathlib.Analysis.Calculus.BumpFunction.Normed

/-! # The relaxed energy and the distributional limit of the currents -/

public section

namespace SpontaneousStochasticity.Interfaces.Current

open Filter Homogenization MeasureTheory Resolvent TopologicalSpace
open scoped Distributions ENNReal Topology
open Occupation Oplimit

/-- The extension of the zero-extended gradient evaluated on the stream times a test.
Its value is computed on smooth mollifications before taking the limit in the
Hölder closure. -/
@[expose] def isLimitCurrent {d : ℕ} {gamma : ℝ} {Q : Opens (Vec d)}
    (hg : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32) (j : OmegaReg d gamma)
    (u : ScalarL2 (Q : Set (Vec d))) (J : Fin d → 𝓓'((⊤ : Opens (Vec d)), ℝ)) : Prop :=
  ∀ (i : Fin d) (psi : 𝓓((⊤ : Opens (Vec d)), ℝ))
    (bump : ℝ → ContDiffBump (0 : Vec d)),
    (∀ eps > 0, (bump eps).rOut = eps) →
    let W := fun x : Vec d => fun k : Fin d => anchoredStream hg j x i k * psi x
    let Wsmooth := fun (eps : ℝ) (x : Vec d) (k : Fin d) =>
      ∫ y, (bump eps).normed volume y * W (x - y) k
    Tendsto (fun eps => -(∫ x in (Q : Set (Vec d)),
      u x * ∑ k : Fin d, fderiv ℝ (fun y => Wsmooth eps y k) x (basisVec k)))
      (𝓝[>] (0 : ℝ)) (𝓝 (J i psi))

/-- The current is uniquely determined when there is a bounded-energy approximating sequence. -/
@[expose] def limitCurrentExistsUniqueStmt : Prop :=
  ∀ (d : ℕ) [NeZero d], ∀ (hd : 2 ≤ d) (gamma : ℝ)
    (hg : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32) (P : ProbabilityMeasure (ShellSequence d))
    (kappa : ℝ), 0 < kappa →
  ∀ (cells : ℕ+ → Set (ShellSequence d)) (Acc Aop Astar Adiss : Set (ShellSequence d)),
    Closed.isClosedCubeEvent hd hg P Acc →
    Smoothrate.isOperatorRateEvent hg P kappa Acc Aop →
    (∀ M, isCurrentsCellEvent hg M (cells M)) →
    ∀ (j : OmegaReg d gamma), j.1 ∈ omegaCur gamma cells Aop Astar Adiss →
    ∀ (reverse : Bool),
    let sample := if reverse then killedNegateSample j else j
    ∀ (M : ℕ+) (u w : ScalarL2 (triadicCube d M : Set (Vec d))) nu trial,
      IsBoundedEnergyTrialSequence hg sample u w nu trial →
        ∃! J, isLimitCurrent hg sample u J

/-- The weak liminf bound and distributional convergence under bounded energy.
The convergence step uses the operator rate lemma. -/
@[expose] def currentsIStmt : Prop :=
  ∀ (d : ℕ) [NeZero d], ∀ (hd : 2 ≤ d) (gamma : ℝ)
    (hg : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32) (P : ProbabilityMeasure (ShellSequence d))
    (kappa : ℝ), 0 < kappa →
  ∀ (cells : ℕ+ → Set (ShellSequence d)) (Acc Aop Astar Adiss : Set (ShellSequence d)),
    Closed.isClosedCubeEvent hd hg P Acc →
    Smoothrate.isOperatorRateEvent hg P kappa Acc Aop →
    (∀ M, isCurrentsCellEvent hg M (cells M)) →
    ∀ (j : OmegaReg d gamma), j.1 ∈ omegaCur gamma cells Aop Astar Adiss →
    ∀ (reverse : Bool),
    let sample := if reverse then killedNegateSample j else j
    ∀ (M : ℕ+) (lam : ℝ), 0 < lam →
      let Q := triadicCube d M
      let H := ScalarL2 (Q : Set (Vec d))
      ∀ (nu : ℕ → {r : ℝ // 0 < r}) (trial : ℕ → DirichletTrial Q) (u w : H),
        Tendsto (fun n => (nu n).1) atTop (𝓝 0) →
        (∀ f : H,
          Tendsto (fun n => ∫ x in (Q : Set (Vec d)),
            (trial n).1.toH1Function.toFun x * f x) atTop
            (𝓝 (∫ x in (Q : Set (Vec d)), u x * f x)) ∧
          Tendsto (fun n => ∫ x in (Q : Set (Vec d)), (trial n).2.1.2 x * f x) atTop
            (𝓝 (∫ x in (Q : Set (Vec d)), w x * f x))) →
        let energy := fun n => currentEnergy hg sample (nu n) (trial n).1.toH1Function (trial n).2
        ENNReal.ofReal (lam * ‖u‖ ^ 2 + lam⁻¹ * ‖w‖ ^ 2) + 2 * currentRelaxation hg sample u w ≤
          liminf (fun n => ENNReal.ofReal
            (lam * ‖(trial n).1.toH1Function.toScalarL2‖ ^ 2 + lam⁻¹ * ‖(trial n).2.1.2‖ ^ 2) +
              energy n) atTop ∧
        ((⨆ n, energy n) < ⊤ → ∃ J, isLimitCurrent hg sample u J ∧ IsCurrentLimit trial J)

/-- Equality in the relaxation holds exactly on the resolvent graph. -/
@[expose] def currentsIiiStmt : Prop :=
  ∀ (d : ℕ) [NeZero d], ∀ (hd : 2 ≤ d) (gamma : ℝ)
    (hg : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32)
    (P : ProbabilityMeasure (ShellSequence d))
    (cells : ℕ+ → Set (ShellSequence d)) (Acc Aop Astar Adiss : Set (ShellSequence d)),
    Closed.isClosedCubeEvent hd hg P Acc → Aop ⊆ Acc →
    ∀ (j : OmegaReg d gamma), j.1 ∈ omegaCur gamma cells Aop Astar Adiss →
    ∀ (reverse : Bool) (M : ℕ+) (lam : ℝ) (hlam : 0 < lam),
      let sample := if reverse then killedNegateSample j else j
      let H := ScalarL2 (triadicCube d M : Set (Vec d))
      ∀ R : H →L[ℝ] H, Closed.isStrongKilledResolventLimit hg sample 0 ((3 : ℝ) ^ M.val) ⟨lam, hlam⟩ R →
      ∀ u w : H, IsEqualityCasePotential hg sample u w ↔ u = R (lam • u + w)

/-- The negative divergence is the weak source limit. -/
@[expose] def currentsLimitDivergenceStmt : Prop :=
  ∀ (d : ℕ) [NeZero d], ∀ (hd : 2 ≤ d) (gamma : ℝ)
    (hg : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32) (P : ProbabilityMeasure (ShellSequence d))
    (kappa : ℝ), 0 < kappa →
  ∀ (cells : ℕ+ → Set (ShellSequence d)) (Acc Aop Astar Adiss : Set (ShellSequence d)),
    Closed.isClosedCubeEvent hd hg P Acc →
    Smoothrate.isOperatorRateEvent hg P kappa Acc Aop →
    (∀ M, isCurrentsCellEvent hg M (cells M)) →
    ∀ (j : OmegaReg d gamma), j.1 ∈ omegaCur gamma cells Aop Astar Adiss →
    ∀ (reverse : Bool),
    let sample := if reverse then killedNegateSample j else j
    ∀ M : ℕ+,
      let Q := triadicCube d M
      ∀ (u w : ScalarL2 (Q : Set (Vec d))) nu trial,
        IsBoundedEnergyTrialSequence hg sample u w nu trial →
        ∀ J, isLimitCurrent hg sample u J →
        ∀ phi : 𝓓(Q, ℝ),
          (∑ i : Fin d, J i (TestFunction.lineDerivCLM ℝ (basisVec i)
            ⟨⇑phi, phi.contDiff, phi.hasCompactSupport, Set.subset_univ _⟩)) =
            ∫ x in (Q : Set (Vec d)), w x * phi x

end SpontaneousStochasticity.Interfaces.Current
