module

public import SpontaneousStochasticity.Grad.StationaryExistence
public import SpontaneousStochasticity.Compare.Translation
public import SpontaneousStochasticity.Riesz.ShellForcing
public import SpontaneousStochasticity.Riesz.RealCoordinates
public import SpontaneousStochasticity.Shell.Restrictions
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic

/-! # Stationary potentials and flux tests -/

@[expose] public section

namespace SpontaneousStochasticity.BlockExpansion

open MeasureTheory Homogenization Filter Grad Algsuperdiff.Frozen.Assumptions
open scoped ENNReal InnerProductSpace Topology

variable {d : ℕ} {γ cstar : ℝ} {P : ProbabilityMeasure (ShellSequence d)}

/-- Local square integrability and divergence freedom on an exhaustion. -/
def SolenoidalRealization (P : ProbabilityMeasure (ShellSequence d))
    (q : ShellSequence d → HilbertVec d) : Prop :=
  ∀ᵐ ω ∂P.toMeasure, ∀ N : ℕ+,
    let g := fun x => (shellRealization q ω x).toVec
    MemVectorL2 (triadicCube d N) g ∧ IsSolenoidalOn (triadicCube d N) g

/-- A measurable spatial potential for an L² gradient. No choice of additive constant
affects the centered quantity. -/
def IsPotential (F : ShellGradientL2 P) (u : ShellSequence d → Vec d → ℝ) : Prop :=
  Measurable (Function.uncurry u) ∧
  ∀ᵐ ω ∂P.toMeasure, ∀ N : ℕ+,
    let Q := (triadicCube d N : Set (Vec d))
    let g := fun x => (shellRealization F ω x).toVec
    MemScalarL2 Q (u ω) ∧ GradMemL2On Q g ∧ HasWeakGradientOn Q (u ω) g

/-- The spatial norm of the centered, rescaled potential on the unit cube. -/
noncomputable def centeredSize (p R : ℝ) (u : Vec d → ℝ) : ℝ≥0∞ :=
  eLpNorm (fun x => R⁻¹ * (u (R • x) - integralAverage (openCube 0 R) u))
    (ENNReal.ofReal (p / (p - 1))) (volume.restrict (openCube (0 : Vec d) 1))

/-- Lemma 4.1. Mean-square sublinearity at the conjugate exponent and the
stationary flux test when only the sum of the products is integrable. -/
def fluxTestStmt : Prop :=
  ∀ (d : ℕ), 2 ≤ d → ∀ (γ cstar : ℝ) (P : ProbabilityMeasure (ShellSequence d)),
    ShellLaw d γ cstar P → ∀ p : ℝ, 2 * d / ((d : ℝ) + 2) < p → p < 2 →
    let V := shellPotentialSpace P ⟨MeasurableSpace.pi, le_rfl⟩
    (∀ F : ShellGradientL2 P, F ∈ V →
      (∃ u, IsPotential F u) ∧
      ∀ u, IsPotential F u →
        (∀ R : ℝ, 0 < R →
          AEMeasurable (fun ω => centeredSize p R (u ω)) P.toMeasure ∧
          (∫⁻ ω, (centeredSize p R (u ω)) ^ 2 ∂P.toMeasure) < ∞) ∧
        Tendsto (fun R : ℝ => ∫⁻ ω, (centeredSize p R (u ω)) ^ 2 ∂P.toMeasure)
          atTop (𝓝 0)) ∧
    ∀ (N : ℕ) (F : Fin N → ShellGradientL2 P) (q : Fin N → ShellSequence d → HilbertVec d),
      (∀ i, F i ∈ V ∧ MemLp (q i) (ENNReal.ofReal p) P.toMeasure ∧
        SolenoidalRealization P (q i)) →
      let S := fun ω => ∑ i, ⟪q i ω, F i ω⟫_ℝ
      Integrable S P.toMeasure → (∫ ω, S ω ∂P.toMeasure) = 0

end SpontaneousStochasticity.BlockExpansion
