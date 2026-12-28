module

public import SpontaneousStochasticity.Statements.Defs.IsViscousPathFamily
public import SpontaneousStochasticity.Statements.Defs.ShellLaw
public import SpontaneousStochasticity.Statements.Defs.IsInviscidLimitFamily
public import SpontaneousStochasticity.Statements.Defs.TriadicCube
public import SpontaneousStochasticity.Statements.Defs.IsEqualityCasePotential
public import SpontaneousStochasticity.Statements.Defs.IsCurrentLimit
public import SpontaneousStochasticity.Statements.Defs.IsBoundedEnergyTrialSequence
public import SpontaneousStochasticity.Statements.Defs.StoppedPotentialProcess
public import SpontaneousStochasticity.Statements.Defs.HasPathGeneratorValue
public import Mathlib.Probability.Martingale.Basic
public import SpontaneousStochasticity.Interfaces.Contract
import SpontaneousStochasticity.Deductions.Results.Main

/-! # Proof of potential, current, and path law -/

public section

namespace SpontaneousStochasticity.Proofs

open Algsuperdiff.Frozen.Assumptions Homogenization MarkovProcess MeasureTheory
open ProbabilityTheory TopologicalSpace
open scoped Distributions ENNReal NNReal

/-- The unconditional proof with the signature of `potentialCurrentPathLaw`. -/
theorem potentialCurrentPathLaw (d : ℕ) (_hd : 2 ≤ d) (cstar : ℝ) (_hcstar : 0 < cstar) :
    ∃ gamma0 : {g : ℝ // 0 < g ∧ g ≤ (1 : ℝ) / 32},
      ∀ (gamma : ℝ) (hgamma : 0 < gamma ∧ gamma ≤ gamma0.1)
        (P : ProbabilityMeasure (ShellSequence d)), ShellLaw d gamma cstar P →
      let hsmall : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32 :=
        ⟨hgamma.1, hgamma.2.trans gamma0.2.2⟩
      ∀ (viscous : OmegaReg d gamma → {v : ℝ // 0 < v} → Vec d → PathLaw d),
        (∀ j nu, IsViscousPathFamily hsmall j nu (viscous j nu)) →
      ∀ (A : Set (ShellSequence d)) (hAreg : A ⊆ OmegaReg d gamma)
        (L : A → Vec d → PathLaw d), IsInviscidLimitFamily P viscous A hAreg L →
      ∃ B : Set (ShellSequence d), ∃ hBA : B ⊆ A,
        MeasurableSet B ∧ P.toMeasure B = 1 ∧
        ∀ j, ∀ hj : j ∈ B,
          let k : A := ⟨j, hBA hj⟩
          let sample : OmegaReg d gamma := ⟨k.1, hAreg k.2⟩
          let IsTest := fun (M : ℕ+) (lam : ℝ) (f : 𝓓(triadicCube d M, ℝ))
            (u : Lp ℝ 2 (volume.restrict (triadicCube d M : Set (Vec d)))) =>
              let fL2 := (f.continuous.memLp_of_hasCompactSupport f.hasCompactSupport).toLp (⇑f)
              IsEqualityCasePotential hsmall sample u (fL2 - lam • u)
          let Represents := fun (M : ℕ+)
            (u : Lp ℝ 2 (volume.restrict (triadicCube d M : Set (Vec d))))
            (v : C(Vec d, ℝ)) =>
              (∀ x ∉ (triadicCube d M : Set (Vec d)), v x = 0) ∧
                ∀ᵐ x ∂volume.restrict (triadicCube d M : Set (Vec d)), v x = u x
          (∀ M : ℕ+,
            let Q := triadicCube d M
            ∀ (u w : Lp ℝ 2 (volume.restrict (Q : Set (Vec d)))) nu trial,
              IsBoundedEnergyTrialSequence hsmall sample u w nu trial →
              ∃! J : Fin d → 𝓓'((⊤ : Opens (Vec d)), ℝ),
                ∀ (w' : Lp ℝ 2 (volume.restrict (Q : Set (Vec d)))) nu' trial',
                  IsBoundedEnergyTrialSequence hsmall sample u w' nu' trial' →
                  IsCurrentLimit trial' J ∧ ∀ phi : 𝓓(Q, ℝ),
                    (∑ i : Fin d, J i
                      (TestFunction.lineDerivCLM ℝ (basisVec i)
                        ⟨⇑phi, phi.contDiff, phi.hasCompactSupport, Set.subset_univ _⟩)) =
                    ∫ x in (Q : Set (Vec d)), w' x * phi x) ∧
          (∀ (M : ℕ+) (lam : ℝ), 0 < lam → ∀ f : 𝓓(triadicCube d M, ℝ),
            (∃! u, IsTest M lam f u) ∧
              ∀ u, IsTest M lam f u → ∃ v, Represents M u v) ∧
          (∀ (M : ℕ+) (u w : Lp ℝ 2 (volume.restrict (triadicCube d M : Set (Vec d)))),
            IsEqualityCasePotential hsmall sample u w ↔
              HasPathGeneratorValue (L k) (triadicCube d M) u (-w)) ∧
          ∀ x : Vec d,
            let Solves := fun law : PathLaw d =>
              law.toMeasure {p : ContinuousPath (Vec d) | p 0 = x} = 1 ∧
              ∀ (M : ℕ+), x ∈ (triadicCube d M : Set (Vec d)) →
                ∀ (lam : ℝ), 0 < lam → ∀ (f : 𝓓(triadicCube d M, ℝ)) u v,
                  IsTest M lam f u → Represents M u v →
                  Martingale (stoppedPotentialProcess (triadicCube d M)
                    lam v ⟨⇑f, f.continuous⟩) ContinuousPath.canonicalFiltration law.toMeasure
            Solves (L k x) ∧ ∀ law, Solves law → law = L k x :=
  SpontaneousStochasticity.Deductions.Results.potentialCurrentPathLaw d _hd cstar _hcstar

end SpontaneousStochasticity.Proofs
