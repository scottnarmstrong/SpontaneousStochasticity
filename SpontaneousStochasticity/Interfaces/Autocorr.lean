module

public import SpontaneousStochasticity.Interfaces.Invariance
public import SpontaneousStochasticity.Statements.Defs.ShellLaw
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.MeasureTheory.Measure.Comap

/-! # The two-particle formula for annealed scalar energy -/

public section

namespace SpontaneousStochasticity.Interfaces.Autocorr

open Algsuperdiff.Frozen.Assumptions Homogenization MarkovProcess MarkovProcess.Semigroup MeasureTheory
open scoped NNReal

/-- Autocorrelation of a deterministic real L² datum. -/
@[expose] noncomputable def scalarAutocorrelation {d : ℕ}
    (f : Lp ℝ 2 (volume.restrict (Set.univ : Set (Vec d)))) (y : Vec d) : ℝ :=
  ∫ x, f x * f (x + y)

/-- Given the stream, the two paths are independent copies started at zero.
The scalar dissipation argument uses the same identity under the sign
pushforward of `P`. -/
@[expose] noncomputable def autocorrelationStmt : Prop :=
  ∀ (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ), 0 < cstar →
    ∃ gamma0 : {g : ℝ // 0 < g ∧ g ≤ (1 : ℝ) / 32},
      ∀ (gamma : ℝ) (hg0 : 0 < gamma ∧ gamma ≤ gamma0.1)
        (P : ProbabilityMeasure (ShellSequence d)), ShellLaw d gamma cstar P →
        let hg : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32 :=
          ⟨hg0.1, hg0.2.trans gamma0.2.2⟩
        let viscous := Viscous.livePathLawFor hd hg
        let L2 := Lp ℝ 2 (volume.restrict (Set.univ : Set (Vec d)))
        ∀ (f : L2) (T : ℝ≥0), 0 < T →
          ∀ mu : Measure (ShellSequence d),
            (mu = P.toMeasure ∨ mu = P.toMeasure.map ShellField.negateSequence) →
            let identity := fun {A : Set (ShellSequence d)} (L : A → Vec d → PathLaw d) =>
              ∀ (S : A → StronglyContinuousContractionSemigroup L2),
                (∀ j, Invariance.isWholeSpacePathSemigroup (L j) (S j)) →
                let sampleLaw := mu.comap (Subtype.val : A → ShellSequence d)
                let energy := fun j : A => ‖S j T f‖ ^ 2
                let paired := fun j : A =>
                  let law := (L j 0).toMeasure
                  ∫ w : ContinuousPath (Vec d) × ContinuousPath (Vec d),
                    scalarAutocorrelation f (w.1 T - w.2 T) ∂(law.prod law)
                Integrable energy sampleLaw ∧ Integrable paired sampleLaw ∧
                  (∫ j, energy j ∂sampleLaw) = ∫ j, paired j ∂sampleLaw
            (∀ nu, identity (fun j => viscous j nu)) ∧
            ∀ (A : Set (ShellSequence d)) (hAreg : A ⊆ OmegaReg d gamma)
              (L : A → Vec d → PathLaw d), IsInviscidLimitFamily P viscous A hAreg L → identity L

end SpontaneousStochasticity.Interfaces.Autocorr
