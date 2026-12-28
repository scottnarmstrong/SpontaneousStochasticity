module

public import SpontaneousStochasticity.CurrentResults.Interfaces.Domain
public import SpontaneousStochasticity.CurrentResults.Interfaces.Variational
public import SpontaneousStochasticity.CurrentResults.Interfaces.Yaglom
public import SpontaneousStochasticity.Interfaces.Current

/-! # Pointwise relaxation, local dissipation and the smooth translated balance -/

@[expose] public section

namespace SpontaneousStochasticity.Deductions

open CurrentResults Filter Homogenization MeasureTheory Resolvent TopologicalSpace Yaglom
open Interfaces.Closed Interfaces.Domain Interfaces.Oplimit
open scoped Distributions ENNReal Topology

noncomputable section

/-- Testing the cell bounds of Proposition 2.13 on a union of cells of side
at most one. Smooth fields on the ambient space include the coordinate test. -/
def cellTestsStmt : Prop :=
  ∀ (d : ℕ), 2 ≤ d → ∀ a : ℝ, 0 < a → a ≤ 1/2 →
    ∃ C : ℝ, 0 < C ∧ ∀ (γ : ℝ) (hg : 0 < γ ∧ γ ≤ 1/32)
      (k : OmegaReg d γ) (M : ℕ+) (ν : PosReal) (K A : ℝ) (B : ℝ → ℝ),
      1 ≤ K → 0 ≤ A → GradientBounds hg k ν M K a A B →
      let Q := triadicCube d M
      ∀ (v : H1Function (Q : Set (Vec d))) (j : CurrentWithDivergence Q)
        (n : ℕ) (S : Finset (Homogenization.TriadicCube d)), S ⊆ cellsAt d M n →
        let U := ⋃ T ∈ S, openCubeSet T
        let r := (3 : ℝ) ^ (-(n : ℤ))
        let μ := volume.restrict U
        ∀ ψ : Vec d → Vec d, ContDiff ℝ (⊤ : ℕ∞) ψ →
          |∫ x, vecDot (v.grad x) (ψ x) ∂μ| ≤ C * A *
            (Real.sqrt K * r ^ (-a / 2) * Real.sqrt (energyOn hg k ν v j U).toReal +
              K * r ^ (1 - a) * (eLpNorm (⇑j.1.2) 2 μ).toReal) *
            ((eLpNorm ψ 2 μ).toReal + r * (eLpNorm (fderiv ℝ ψ) 2 μ).toReal)

/-- The single fractional order needed for the current pairing of Proposition 2.15
on a specified cell and operator event. -/
def pairingOrderStmt : Prop :=
  ∀ (d : ℕ) [NeZero d] (hd : 2 ≤ d) (γ : ℝ) (hg : 0 < γ ∧ γ ≤ 1/32)
    (P : ProbabilityMeasure (ShellSequence d)) (κ : ℝ), 0 < κ →
  ∀ (Acc Aop : Set (ShellSequence d)), isClosedCubeEvent hd hg P Acc →
    Interfaces.Smoothrate.isOperatorRateEvent hg P κ Acc Aop →
    ∀ (M : ℕ+) (E : Set (ShellSequence d)), isCurrentsCellEvent hg M E →
    ∀ j : OmegaReg d γ, j.1 ∈ E → j.1 ∈ Aop → ∀ b : Bool,
      let k := if b then killedNegateSample j else j
      ∃ s C : ℝ, 1 - γ < s ∧ s < 1 - γ / 2 ∧ 0 ≤ C ∧
        ∀ ν : PosReal, ν.1 ≤ 1 → ∀ t : DirichletTrial (triadicCube d M),
          let e := currentEnergy hg k ν t.1.toH1Function t.2
          e < ⊤ ∧ HasSobolevNormLE s (extendedPotential t)
            (C * Real.sqrt (‖potential t‖ ^ 2 + ‖t.2.1.2‖ ^ 2 + e.toReal))

/-- Convergence and uniform estimates of Steps 1 and 2 of Lemma 10.9. -/
def graphBoundsStmt : Prop :=
  OnSignedPaths fun d _ γ hg k L _ =>
    CubeBounds γ L ∧ CutoffBounds γ L ∧
    ∀ G : Opens (Vec d), isScalarGeneratorDomainSet G →
      ∀ u v, HasPathGeneratorValue L G u v →
        UnitApproximation (anchoredStream hg k) G u v

/-- The current and intrinsic dissipation pairing in Lemma 10.9 before taking
the limit of the weighted viscous energies. -/
def graphPairingStmt : Prop :=
  OnSignedPaths fun d _ γ hg k L _ =>
    let K := anchoredStream hg k
    CubeBounds γ L ∧ CutoffBounds γ L ∧
    ∀ G : Opens (Vec d), isScalarGeneratorDomainSet G →
      ∀ u v, HasPathGeneratorValue L G u v →
        UnitApproximation K G u v ∧ GraphCurrent γ K G u v ∧
        ∀ χ : 𝓓(G, ℝ), ∃! D : ℝ, IsLocalDissipation γ K u v χ D

/-- The smooth case of Lemma 12.1, with the translated source and the
molecular term at the unshifted point. -/
def smoothBalanceStmt : Prop :=
  ∀ (d : ℕ), 2 ≤ d → ∀ (h : SmoothStream d) (ν lam : PosReal)
    (f : WholeL2 d) (w : H1Pair d), IsSmoothResolvent h ν lam f w →
    ∀ r : PosReal,
      (∀ e : UnitSphere d, Integrable (smoothFluxDensity h w.1 r e)) ∧
      Integrable (fun e : UnitSphere d => ∫ x, smoothFluxDensity h w.1 r e x)
        (directionMeasure d) ∧
      TranslatedBalance ν lam f w r (smoothFlux h w.1 r)

end

end SpontaneousStochasticity.Deductions
