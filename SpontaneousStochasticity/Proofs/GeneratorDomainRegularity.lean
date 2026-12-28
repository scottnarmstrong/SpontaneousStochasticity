module

public import SpontaneousStochasticity.Statements.Defs.IsViscousPathFamily
public import SpontaneousStochasticity.Interfaces.Domain
public import SpontaneousStochasticity.Interfaces.Contract
public import SpontaneousStochasticity.Statements.Defs.ShellLaw
public import SpontaneousStochasticity.Statements.Defs.IsInviscidLimitFamily
public import SpontaneousStochasticity.Statements.Defs.TriadicCube
public import SpontaneousStochasticity.Statements.Defs.HasPathGeneratorValue
public import SpontaneousStochasticity.Statements.Defs.MemLocalSobolev
import SpontaneousStochasticity.Deductions.Results.Main

/-! # The subcritical and endpoint clauses of Theorem 1.8 -/

public section

namespace SpontaneousStochasticity.Proofs

open Algsuperdiff.Frozen.Assumptions Homogenization MeasureTheory TopologicalSpace
open scoped Distributions

/-- The unconditional proof of `generatorDomainRegularity`. -/
theorem generatorDomainRegularity (d : ℕ) (_hd : 2 ≤ d) (cstar : ℝ) (_hcstar : 0 < cstar) :
    ∃ gamma0 : {g : ℝ // 0 < g ∧ g ≤ (1 : ℝ) / 32},
      ∀ (gamma : ℝ) (hgamma : 0 < gamma ∧ gamma ≤ gamma0.1)
        (P : ProbabilityMeasure (ShellSequence d)), ShellLaw d gamma cstar P →
      let hsmall : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32 :=
        ⟨hgamma.1, hgamma.2.trans gamma0.2.2⟩
      ∀ (viscous : OmegaReg d gamma → {v : ℝ // 0 < v} → Vec d → PathLaw d),
        (∀ j nu, IsViscousPathFamily hsmall j nu (viscous j nu)) →
      ∀ (A : Set (ShellSequence d)) (hAreg : A ⊆ OmegaReg d gamma)
        (L : A → Vec d → PathLaw d), IsInviscidLimitFamily P viscous A hAreg L →
      ∃ B : Set (ShellSequence d), ∃ _hBA : B ⊆ A,
        SignInvariant B ∧ MeasurableSet B ∧ P.toMeasure B = 1 ∧
        ∀ j ∈ B, ∀ k : A, (k.1 = j ∨ k.1 = ShellField.negateSequence j) →
          let critical := 1 - gamma / 2
          let IsDomain := fun G : Opens (Vec d) => G = ⊤ ∨ ∃ M : ℕ+, G = triadicCube d M
          (∀ s : ℝ, s < critical → ∀ zeta : 𝓓((⊤ : Opens (Vec d)), ℝ),
            ∃ C : ℝ, 0 ≤ C ∧ ∀ G : Opens (Vec d), IsDomain G →
              tsupport (⇑zeta) ⊆ (G : Set (Vec d)) →
              ∀ (u v : Lp ℝ 2 (volume.restrict (G : Set (Vec d)))),
                HasPathGeneratorValue (L k) G u v →
                HasSobolevNormLE s (fun x => zeta x * u x) (C * (‖u‖ + ‖v‖))) ∧
          (∀ (M : ℕ+) (s : ℝ), s < critical →
            let G := triadicCube d M
            ∃ C : ℝ, 0 ≤ C ∧ ∀ (u v : Lp ℝ 2 (volume.restrict (G : Set (Vec d)))),
              HasPathGeneratorValue (L k) G u v →
              HasSobolevNormLE s ((G : Set (Vec d)).indicator (⇑u)) (C * (‖u‖ + ‖v‖))) ∧
          ∀ G : Opens (Vec d), IsDomain G →
            ∀ (u v : Lp ℝ 2 (volume.restrict (G : Set (Vec d)))),
              HasPathGeneratorValue (L k) G u v →
              (∀ U : Opens (Vec d), U ≤ G → IsConnected (U : Set (Vec d)) →
                let IsConstant := ∃ a : ℝ, ∀ᵐ x ∂volume.restrict (U : Set (Vec d)), u x = a
                (MemLocalSobolev critical U (⇑u) ↔ IsConstant) ∧
                  (IsConstant → ∀ᵐ x ∂volume.restrict (U : Set (Vec d)), v x = 0)) ∧
              (MemLocalSobolev critical G (⇑u) ↔ u = 0) ∧
              (MemLocalSobolev 1 G (⇑u) → u = 0) ∧
              ((∃ f : Vec d → ℝ, ContDiffOn ℝ (⊤ : ℕ∞) f (G : Set (Vec d)) ∧
                ∀ᵐ x ∂volume.restrict (G : Set (Vec d)), u x = f x) → u = 0) :=
  SpontaneousStochasticity.Deductions.Results.generatorDomainRegularity d _hd cstar _hcstar

end SpontaneousStochasticity.Proofs
