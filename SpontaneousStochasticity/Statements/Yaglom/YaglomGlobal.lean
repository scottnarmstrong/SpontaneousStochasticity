module

import SpontaneousStochasticity.Proofs.Yaglom.YaglomGlobal
public import SpontaneousStochasticity.Statements.Defs.Yaglom.IsWholeSpaceWeakResolvent
public import SpontaneousStochasticity.Statements.Defs.Yaglom.RightZero
public import SpontaneousStochasticity.Statements.Defs.Yaglom.IsFluxLimit
public import SpontaneousStochasticity.Statements.Defs.Yaglom.OccupationVariance
public import SpontaneousStochasticity.Statements.Defs.Yaglom.TotalDissipation
public import SpontaneousStochasticity.Statements.Defs.HasPathGeneratorValue
public import SpontaneousStochasticity.Statements.Defs.IsInviscidLimitFamily
public import SpontaneousStochasticity.Statements.Defs.IsViscousPathFamily
public import SpontaneousStochasticity.Statements.Defs.ShellLaw
import Mathlib.Analysis.Distribution.TemperedDistribution

/-! Yaglom's law. -/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace SpontaneousStochasticity.Yaglom

open Algsuperdiff.Frozen.Assumptions Filter Homogenization MarkovProcess MeasureTheory
  TopologicalSpace TemperedDistribution
open scoped Distributions ENNReal NNReal Topology Matrix.Norms.Elementwise

/-- Theorems 1.5 and 12.2: Yaglom's law for the damped stationary scalar. -/
theorem yaglomGlobal (d : ℕ) (_hd : 2 ≤ d) (cstar : ℝ) (_hcstar : 0 < cstar) :
    ∃ gamma0 : {g : ℝ // 0 < g ∧ g ≤ (1 : ℝ) / 32},
      ∀ (gamma : ℝ) (hgamma : 0 < gamma ∧ gamma ≤ gamma0.1)
        (P : ProbabilityMeasure (ShellSequence d)), ShellLaw d gamma cstar P →
      let hg : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32 := ⟨hgamma.1, hgamma.2.trans gamma0.2.2⟩
      ∀ (viscous : OmegaReg d gamma → PosReal → Vec d → PathLaw d),
        (∀ j nu, IsViscousPathFamily hg j nu (viscous j nu)) →
      ∀ (A : Set (ShellSequence d)) (hAreg : A ⊆ OmegaReg d gamma)
        (L : A → Vec d → PathLaw d), IsInviscidLimitFamily P viscous A hAreg L →
      ∃ (B : Set (ShellSequence d)), B ⊆ A ∧ SignInvariant B ∧ MeasurableSet B ∧ P.toMeasure B = 1 ∧
        ∀ j ∈ B, ∀ k : A, (k.1 = j ∨ k.1 = ShellField.negateSequence j) →
          ∀ lam : PosReal, ∀ f : WholeL2 d, f ≠ 0 →
          ∃ (u : WholeL2 d) (w : PosReal → H1Pair d) (Y : PosReal → PosReal → ℝ),
            HasPathGeneratorValue (L k) ⊤ u (lam.1 • u - f) ∧
            (∀ u' : WholeL2 d, HasPathGeneratorValue (L k) ⊤ u' (lam.1 • u' - f) → u' = u) ∧
            (∀ nu, IsWholeSpaceWeakResolvent hg ⟨k.1, hAreg k.2⟩ nu lam.1 f (w nu)) ∧
            (∀ nu r, IsFluxLimit (fun x => -anchoredStream hg ⟨k.1, hAreg k.2⟩ x) nu lam f r (Y nu r)) ∧
            let D := totalDissipation u (lam.1 • u - f)
            let V := occupationVariance (L k) lam f
            Integrable (fun x => f x * u x) ∧ Integrable (fun x => u x * (lam.1 • u - f) x) ∧
            (∀ᵐ x ∂volume,
              (∀ᵐ p : ContinuousPath (Vec d) ∂(L k x).toMeasure,
                IntegrableOn (fun t : ℝ => Real.exp (-lam.1 * t) * f (p t.toNNReal)) (Set.Ici 0)) ∧
              Integrable (occupationIntegral Set.univ lam.1 (⇑f)) (L k x).toMeasure ∧
              Integrable (fun p => (occupationIntegral Set.univ lam.1 (⇑f) p)^2)
                (L k x).toMeasure) ∧
            Integrable V ∧ D = scalarProduct (⇑f) (⇑u) - lam.1 * ‖u‖^2 ∧
            Tendsto (fun nu => nu.1 * ‖(w nu).2‖^2) rightZero (𝓝 D) ∧
            D = lam.1 * (∫ x, V x) ∧ 0 < D ∧
            (∃ Y0 : PosReal → ℝ, (∀ r, Tendsto (fun nu => Y nu r) rightZero (𝓝 (Y0 r))) ∧
              Tendsto (fun r => Y0 r / r.1) rightZero (𝓝 (-(4 / (d : ℝ)) * D))) ∧
            ∀ R : PosReal → PosReal, Tendsto R rightZero rightZero →
              Tendsto (fun nu => (R nu).1 / Real.sqrt nu.1) rightZero atTop →
              Tendsto (fun nu => Y nu (R nu) / (R nu).1) rightZero (𝓝 (-(4 / (d : ℝ)) * D)) :=
  by exact SpontaneousStochasticity.Proofs.yaglomGlobal d _hd cstar _hcstar

end SpontaneousStochasticity.Yaglom
