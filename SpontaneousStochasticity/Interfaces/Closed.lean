module

public import SpontaneousStochasticity.Interfaces.Bilinear
public import SpontaneousStochasticity.Pairing.ClosedMapL2
public import SpontaneousStochasticity.Pairing.Basic
public import Mathlib.Algebra.BigOperators.Fin
public import SpontaneousStochasticity.Statements.Defs.IsViscousPathFamily
public import Mathlib.Analysis.InnerProductSpace.Adjoint

/-! # Interfaces for limits on closed cubes -/

public section

namespace SpontaneousStochasticity.Interfaces.Closed

open Algsuperdiff.Frozen.Assumptions Homogenization MarkovProcess MeasureTheory Resolvent Filter
open DivergenceFormProcess.Form.ZeroTraceSobolev
open scoped ENNReal Topology BigOperators

/-- The convergence property defining a closed-cube iterate at viscosity zero. -/
@[expose] def isClosedCubeIterateLimit {d : ℕ} [NeZero d] {gamma : ℝ} (hd : 2 ≤ d)
    (hg : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32) (j : OmegaReg d gamma)
    (adjoint : Bool) (z : Vec d) {r : ℝ} (hr : 0 < r)
    (lam : Set.Ioi (0 : ℝ)) (f : KilledBoundedLoad (openCube z r))
    (tail : List (Set.Ioi (0 : ℝ) × KilledBoundedLoad (openCube z r)))
    (u : C(closure (openCube z r), ℝ)) : Prop :=
  let j' := if adjoint then killedNegateSample j else j
  Tendsto (fun nu : Set.Ioi (0 : ℝ) => killedIteratedResolventRep hd hg j' z hr nu lam f tail)
    (comap Subtype.val (𝓝[>] (0 : ℝ))) (𝓝 u) ∧
  ∀ x : closure (openCube z r), (x : Vec d) ∉ openCube z r → u x = 0

/-- The full closed-cube event. Continuous data are read as their bounded
restrictions to the open cube. -/
@[expose] def isClosedCubeEvent {d : ℕ} [NeZero d] {gamma : ℝ} (hd : 2 ≤ d)
    (hg : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32)
    (P : ProbabilityMeasure (ShellSequence d)) (E : Set (ShellSequence d)) : Prop :=
  MeasurableSet E ∧ P.toMeasure E = 1 ∧ E ⊆ OmegaReg d gamma ∧
    ∀ (j : OmegaReg d gamma), j.1 ∈ E →
      ∀ (M : ℤ) (n : Fin d → ℤ) (k : ℕ),
        let z : Vec d := fun i => (3 : ℝ) ^ (M - 2) * (n i : ℝ)
        let r := (3 : ℝ) ^ M
        let Q := openCube z r
        ∀ (lam : Set.Ioi (0 : ℝ)) (discounts : Fin k → Set.Ioi (0 : ℝ))
          (f : KilledBoundedLoad Q) (data : Fin k → KilledBoundedLoad Q),
          (∃ g : C(closure Q, ℝ), f.1 =ᵐ[volume.restrict Q] Pairing.pairingClosedMapExtension g) →
          (∀ i, ∃ g : C(closure Q, ℝ),
            (data i).1 =ᵐ[volume.restrict Q] Pairing.pairingClosedMapExtension g) →
          ∀ adjoint : Bool, ∃! u : C(closure Q, ℝ),
            isClosedCubeIterateLimit hd hg j adjoint z (zpow_pos zero_lt_three M) lam f
              (List.ofFn fun i => (discounts i, data i)) u

/-- The probability-one closed-cube event exists under the standing assumptions. -/
@[expose] def closedCubeEventExistsStmt : Prop :=
  ∀ (d : ℕ) (cstar : ℝ) (hd : 2 ≤ d), 0 < cstar →
    letI : NeZero d := ⟨Nat.ne_of_gt (lt_of_lt_of_le Nat.zero_lt_two hd)⟩
    ∃ gamma0 : ℝ, 0 < gamma0 ∧
      ∃ hcap : gamma0 ≤ 1 / 32,
      ∀ (gamma : ℝ) (hg : 0 < gamma) (hsmall : gamma ≤ gamma0)
        (P : ProbabilityMeasure (ShellSequence d)), ShellLaw d gamma cstar P →
        ∃ E, isClosedCubeEvent hd ⟨hg, hsmall.trans hcap⟩ P E

/-- The strong limit on scalar L². -/
@[expose] def isStrongKilledResolventLimit {d : ℕ} [NeZero d] {gamma : ℝ}
    (hg : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32) (j : OmegaReg d gamma)
    (z : Vec d) (r : ℝ) (lam : Set.Ioi (0 : ℝ))
    (R : ScalarL2 (openCube z r) →L[ℝ] ScalarL2 (openCube z r)) : Prop :=
  ∀ f : ScalarL2 (openCube z r),
    Tendsto (fun nu : Set.Ioi (0 : ℝ) =>
      toL2 (killedResolvent hg j z r nu.property lam.property.le f))
      (comap Subtype.val (𝓝[>] (0 : ℝ))) (𝓝 (R f))

/-- Convergence on the dense zero-boundary continuous loads extends to strong
convergence on L². -/
@[expose] def closedCubeStrongL2Stmt : Prop :=
  ∀ (d : ℕ) (hd : 2 ≤ d) (gamma : ℝ) (hg : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32),
    letI : NeZero d := ⟨Nat.ne_of_gt (lt_of_lt_of_le Nat.zero_lt_two hd)⟩
    ∀ (j : OmegaReg d gamma) (adjoint : Bool) (M : ℕ+) (lam : Set.Ioi (0 : ℝ)),
      let j' := if adjoint then killedNegateSample j else j
      let z : Vec d := 0
      let r := (3 : ℝ) ^ (M : ℕ)
      let Q := openCube z r
      (∀ (f : KilledBoundedLoad Q) (v : C(closure Q, ℝ)),
        (∀ x : closure Q, (x : Vec d) ∉ Q → v x = 0) →
        f.1 =ᵐ[volume.restrict Q] Pairing.pairingClosedMapExtension v →
        ∃ u, isClosedCubeIterateLimit hd hg j adjoint z (pow_pos zero_lt_three (M : ℕ)) lam f [] u) →
      ∃! R : ScalarL2 Q →L[ℝ] ScalarL2 Q, ‖R‖ ≤ (lam : ℝ)⁻¹ ∧
        isStrongKilledResolventLimit hg j' z r lam R ∧
        ∀ (f : KilledBoundedLoad Q) (v u : C(closure Q, ℝ)),
          (∀ x : closure Q, (x : Vec d) ∉ Q → v x = 0) →
          f.1 =ᵐ[volume.restrict Q] Pairing.pairingClosedMapExtension v →
          isClosedCubeIterateLimit hd hg j adjoint z (pow_pos zero_lt_three (M : ℕ)) lam f [] u →
          R f.1 =ᵐ[volume.restrict Q] Pairing.pairingClosedMapExtension u

/-- The two strong L² limits on the centered cube exist and are adjoints. -/
@[expose] def closedCubeStrongOperatorStmt : Prop :=
  ∀ (d : ℕ) (hd : 2 ≤ d) (gamma cstar : ℝ) (hg : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32),
    letI : NeZero d := ⟨Nat.ne_of_gt (lt_of_lt_of_le Nat.zero_lt_two hd)⟩
    ∀ (P : ProbabilityMeasure (ShellSequence d)), ShellLaw d gamma cstar P →
      ∀ E, isClosedCubeEvent hd hg P E →
        ∀ (j : OmegaReg d gamma), j.1 ∈ E →
          ∀ (M : ℕ+) (lam : Set.Ioi (0 : ℝ)),
            let z : Vec d := 0
            let r := (3 : ℝ) ^ (M : ℕ)
            let Q := openCube z r
            ∃ (R S : ScalarL2 Q →L[ℝ] ScalarL2 Q),
              isStrongKilledResolventLimit hg j z r lam R ∧
              isStrongKilledResolventLimit hg (killedNegateSample j) z r lam S ∧
              ‖R‖ ≤ (lam : ℝ)⁻¹ ∧ ‖S‖ ≤ (lam : ℝ)⁻¹ ∧
              ContinuousLinearMap.adjoint R = S

/-- The interior transform has a continuous extension to the cube closure,
converging uniformly. -/
@[expose] def closedCubeExitTransformStmt : Prop :=
  ∀ (d : ℕ) (hd : 2 ≤ d) (gamma cstar : ℝ) (hg : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32),
    letI : NeZero d := ⟨Nat.ne_of_gt (lt_of_lt_of_le Nat.zero_lt_two hd)⟩
    ∀ (P : ProbabilityMeasure (ShellSequence d)), ShellLaw d gamma cstar P →
      ∀ E, isClosedCubeEvent hd hg P E →
        ∀ (j : OmegaReg d gamma), j.1 ∈ E →
          ∀ (M : ℤ) (n : Fin d → ℤ) (lam : Set.Ioi (0 : ℝ)) (adjoint : Bool),
            let j' := if adjoint then killedNegateSample j else j
            let z : Vec d := fun i => (3 : ℝ) ^ (M - 2) * (n i : ℝ)
            let r := (3 : ℝ) ^ M
            let hr : 0 < r := zpow_pos zero_lt_three M
            let Q := openCube z r
            letI : IsFiniteMeasure (volume.restrict Q) :=
              (killed_openCube_domain z r).isFiniteMeasure_restrict_volume
            let f : KilledBoundedLoad Q :=
              ⟨Lp.const 2 (volume.restrict Q) (1 : ℝ),
                (memLp_const (p := ∞) (μ := volume.restrict Q) (1 : ℝ)).ae_eq
                  (Lp.coeFn_const 2 (volume.restrict Q) (1 : ℝ)).symm⟩
            ∀ u, isClosedCubeIterateLimit hd hg j adjoint z hr lam f [] u →
              let ext := fun nu : Set.Ioi (0 : ℝ) =>
                1 - (lam : ℝ) • killedResolventRep hd hg j' z hr nu.property lam.property.le f.1 f.2
              (∀ (nu : Set.Ioi (0 : ℝ)) (L : Vec d → PathLaw d),
                IsViscousPathFamily hg j' nu L →
                ∀ x : Q, ext nu ⟨x.1, subset_closure x.2⟩ =
                  ∫ w, if ContinuousPath.exitTime Q w = ⊤ then 0 else
                    Real.exp (-(lam : ℝ) * (ContinuousPath.exitTime Q w).toReal)
                    ∂(L x.1).toMeasure) ∧
              Tendsto ext (comap Subtype.val (𝓝[>] (0 : ℝ))) (𝓝 (1 - (lam : ℝ) • u))

end SpontaneousStochasticity.Interfaces.Closed
