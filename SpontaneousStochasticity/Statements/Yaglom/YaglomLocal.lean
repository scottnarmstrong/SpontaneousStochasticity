module

import SpontaneousStochasticity.Proofs.Yaglom.YaglomLocal
public import SpontaneousStochasticity.Statements.Defs.Yaglom.SphereMean
public import SpontaneousStochasticity.Statements.Defs.Yaglom.IsLocalDissipation
public import SpontaneousStochasticity.Statements.Defs.Yaglom.NormalComponent
public import SpontaneousStochasticity.Statements.Defs.Yaglom.OddNormalComponent
public import SpontaneousStochasticity.Statements.Defs.Yaglom.HasWeakDivergence
public import SpontaneousStochasticity.Statements.Defs.Yaglom.HolderExponent
public import SpontaneousStochasticity.Statements.Defs.Yaglom.IsLocalField
public import SpontaneousStochasticity.Statements.Defs.Yaglom.WindowBuffer
public import SpontaneousStochasticity.Statements.Defs.Yaglom.NonconstantOnComponent
public import SpontaneousStochasticity.Statements.Defs.HasPathGeneratorValue
public import SpontaneousStochasticity.Statements.Defs.IsInviscidLimitFamily
public import SpontaneousStochasticity.Statements.Defs.IsViscousPathFamily
public import SpontaneousStochasticity.Statements.Defs.ShellLaw
public import SpontaneousStochasticity.Statements.Defs.TriadicCube

/-! Yaglom's law. -/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace SpontaneousStochasticity.Yaglom

open Algsuperdiff.Frozen.Assumptions Filter Homogenization MarkovProcess MeasureTheory
  TopologicalSpace TemperedDistribution
open scoped Distributions ENNReal NNReal Topology Matrix.Norms.Elementwise

/-- Theorem 12.3: the local form of Yaglom's law at zero viscosity. -/
theorem yaglomLocal (d : ℕ) (_hd : 2 ≤ d) (cstar : ℝ) (_hcstar : 0 < cstar) :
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
          ∀ G : Opens (Vec d), (G = ⊤ ∨ ∃ M : ℕ+, G = triadicCube d M) →
          ∀ u v : Lp ℝ 2 (volume.restrict (G : Set (Vec d))), HasPathGeneratorValue (L k) G u v →
          ∀ chi : 𝓓(G, ℝ), (∀ x, 0 ≤ chi x) → ∀ r0 : PosReal, WindowBuffer chi r0 →
          ∃ (D : ℝ) (F : SepBall d r0 → EVec d) (g : SepBall d r0 → ℝ),
            IsLocalDissipation gamma K u v chi D ∧ IsLocalField gamma K u v chi r0 F g ∧
            HasWeakDivergence F g ∧
            (∀ beta : ℝ, 0 < beta → beta < 1 - gamma → HolderExponent F beta ∧ HolderExponent g beta) ∧
            (let z : SepBall d r0 := ⟨0, by simpa [SepBall] using r0.2⟩
             F z = 0 ∧ g z = D ∧ 0 ≤ D) ∧
            (∀ eps : ℝ, 0 < eps → ∃ C : ℝ, 0 ≤ C ∧ ∀ (r : PosReal) (hr : r.1 < r0.1),
              Integrable (normalComponent hr F) (directionMeasure d) ∧
              Integrable (oddNormalComponent hr F) (directionMeasure d) ∧
              |sphereMean (normalComponent hr F) - (r.1 / (d : ℝ)) * D| ≤
                C * Real.rpow r.1 (2 - gamma - eps) ∧
              |sphereMean (oddNormalComponent hr F) + (4 * r.1 / (d : ℝ)) * D| ≤
                4 * C * Real.rpow r.1 (2 - gamma - eps)) ∧
            (NonconstantOnComponent u chi → 0 < D) :=
  by exact SpontaneousStochasticity.Proofs.yaglomLocal d _hd cstar _hcstar

end SpontaneousStochasticity.Yaglom
