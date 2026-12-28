module

public import SpontaneousStochasticity.Deductions.InterfacesCurrents
public import SpontaneousStochasticity.Statements.Defs.Yaglom.HasWeakDivergence
public import SpontaneousStochasticity.Statements.Defs.Yaglom.HolderExponent
public import SpontaneousStochasticity.Statements.Defs.Yaglom.IsLocalField
public import SpontaneousStochasticity.Statements.Defs.Yaglom.NonconstantOnComponent
public import SpontaneousStochasticity.Statements.Defs.Yaglom.NormalComponent
public import SpontaneousStochasticity.Statements.Defs.Yaglom.OddNormalComponent
public import SpontaneousStochasticity.Statements.Defs.Yaglom.WindowBuffer
import SpontaneousStochasticity.Deductions.Angular.WindowLaw
import SpontaneousStochasticity.DissipationTheorem.PathFamilies

/-! # Local Yaglom law at zero viscosity -/

public section

namespace SpontaneousStochasticity.Deductions.Angular

open Algsuperdiff.Frozen.Assumptions CurrentResults Filter Homogenization MarkovProcess MeasureTheory
  TopologicalSpace Yaglom
open scoped Distributions ENNReal NNReal Topology

/-- Theorem 12.3. The windowed flux at zero viscosity has the local dissipation
as its divergence at zero and the corresponding first-order spherical mean. -/
theorem yaglomLocal (hDissipation : localDissipationStmt) (hAngular : angularFluxStmt)
    (d : ℕ) (_hd : 2 ≤ d) (cstar : ℝ) (_hcstar : 0 < cstar) :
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
            (NonconstantOnComponent u chi → 0 < D) := by
  have : NeZero d := ⟨by omega⟩
  obtain ⟨gamma0, hgamma0⟩ := hDissipation d _hd cstar _hcstar
  refine ⟨gamma0, fun gamma hgamma P hP => ?_⟩
  dsimp only
  intro viscous hviscous A hAreg L hL
  let hg : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32 := ⟨hgamma.1, hgamma.2.trans gamma0.2.2⟩
  have hcanon := DissipationTheorem.dissipation_viscousFamily_eq _hd hg hviscous
  obtain ⟨B, hBA, hS, hm, hfull, hgraph⟩ := hgamma0 gamma hgamma P hP A hAreg L (hcanon ▸ hL)
  refine ⟨B, hBA, hS, hm, hfull, fun j hj k hk => ?_⟩
  have hkB : k.1 ∈ B := hk.elim (fun h => h.symm ▸ hj) (fun h => h.symm ▸ (hS j).2 hj)
  obtain ⟨⟨hfacts, _⟩, hcut, _⟩ := hgraph k hkB
  intro G hG u v hu χ hχ r₀ hbuffer
  exact window_law hAngular _hd ⟨k.1, hAreg k.2⟩ hfacts hcut hG hu χ hχ r₀ hbuffer

end SpontaneousStochasticity.Deductions.Angular
