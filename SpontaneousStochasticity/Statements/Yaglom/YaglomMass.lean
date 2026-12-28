module

import SpontaneousStochasticity.Proofs.Yaglom.YaglomMass
public import SpontaneousStochasticity.Statements.Defs.Yaglom.TotalDissipation
public import SpontaneousStochasticity.Statements.Defs.Yaglom.IsLocalDissipation
public import SpontaneousStochasticity.Statements.Defs.Yaglom.DilatedWindow
public import SpontaneousStochasticity.Statements.Defs.Yaglom.WindowSup
public import SpontaneousStochasticity.Statements.Defs.HasPathGeneratorValue
public import SpontaneousStochasticity.Statements.Defs.IsInviscidLimitFamily
public import SpontaneousStochasticity.Statements.Defs.IsViscousPathFamily
public import SpontaneousStochasticity.Statements.Defs.ShellLaw

/-! Yaglom's law. -/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace SpontaneousStochasticity.Yaglom

open Algsuperdiff.Frozen.Assumptions Filter Homogenization MarkovProcess MeasureTheory
  TopologicalSpace TemperedDistribution
open scoped Distributions ENNReal NNReal Topology Matrix.Norms.Elementwise

/-- Proposition 12.5: the total mass of the local dissipation. -/
theorem yaglomMass (d : ℕ) (_hd : 2 ≤ d) (cstar : ℝ) (_hcstar : 0 < cstar) :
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
          let K := anchoredStream hg ⟨k.1, hAreg k.2⟩
          ∀ u v : WholeL2 d, HasPathGeneratorValue (L k) ⊤ u v →
          Integrable (fun x => u x * v x) ∧
          ∀ chi : 𝓓((⊤ : Opens (Vec d)), ℝ), (∀ x, 0 ≤ chi x) →
          ∃ D : ℝ, IsLocalDissipation gamma K u v chi D ∧
            0 ≤ D ∧ D ≤ windowSup chi * totalDissipation u v ∧
            ((∀ x, chi x ≤ 1) → (∀ᶠ x in 𝓝 0, chi x = 1) →
              ∃ DR JR : PosReal → ℝ,
                (∀ R : PosReal,
                  let chiR := dilatedWindow chi R
                  IsLocalDissipation (G := ⊤) gamma K u v chiR (DR R) ∧
                  IsCurrentPair (G := ⊤) gamma K u (tsupport (⇑chiR))
                    (windowGrad chiR (⇑u)) (JR R)) ∧
                Tendsto DR (Filter.comap Subtype.val atTop) (𝓝 (totalDissipation u v)) ∧
                Tendsto JR (Filter.comap Subtype.val atTop) (𝓝 0)) :=
  by exact SpontaneousStochasticity.Proofs.yaglomMass d _hd cstar _hcstar

end SpontaneousStochasticity.Yaglom
