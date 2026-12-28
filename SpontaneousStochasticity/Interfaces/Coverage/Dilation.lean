module

public import SpontaneousStochasticity.Statements.Defs.ShellLaw
public import SpontaneousStochasticity.Interfaces.Invariance
public import Mathlib.MeasureTheory.Measure.Comap

/-! # Dilated data: the statement -/

public section

namespace SpontaneousStochasticity.Interfaces.Coverage

open Algsuperdiff.Frozen.Assumptions Filter Homogenization MarkovProcess.Semigroup MeasureTheory
open scoped NNReal Topology

/-- The spatial dilation formula for a representative of a real L² datum. -/
@[expose] noncomputable def dilatedScalarDatum {d : ℕ} (f : Vec d → ℝ) (m : ℕ) (x : Vec d) : ℝ :=
  (3 : ℝ) ^ (-(d : ℝ) * (m : ℝ) / 2) * f ((3 : ℝ) ^ (-(m : ℤ)) • x)

/-- The annealed dilation identity, vanishing mean loss, and one deterministic subsequence for
almost sure convergence at every positive time and for both signs. -/
@[expose] noncomputable def dissDilationStmt : Prop :=
  ∀ (d : ℕ), 2 ≤ d → ∀ (cstar : ℝ), 0 < cstar →
    ∃ gamma0 : {g : ℝ // 0 < g ∧ g ≤ (1 : ℝ) / 32},
      ∀ (gamma : ℝ) (hgamma : 0 < gamma ∧ gamma ≤ gamma0.1)
        (P : ProbabilityMeasure (ShellSequence d)), ShellLaw d gamma cstar P →
        let hg : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32 := ⟨hgamma.1, hgamma.2.trans gamma0.2.2⟩
        ∀ (viscous : OmegaReg d gamma → {v : ℝ // 0 < v} → Vec d → PathLaw d),
          (∀ j nu, IsViscousPathFamily hg j nu (viscous j nu)) →
        ∀ (A : Set (ShellSequence d)) (hAreg : A ⊆ OmegaReg d gamma)
          (L : A → Vec d → PathLaw d), IsInviscidLimitFamily P viscous A hAreg L →
        let L2 := Lp ℝ 2 (volume.restrict (Set.univ : Set (Vec d)))
        ∃ S : A → StronglyContinuousContractionSemigroup L2,
          (∀ j, Invariance.isWholeSpacePathSemigroup (L j) (S j)) ∧
          ∀ f : L2, ∃ fDil : ℕ → L2,
            (∀ m, (⇑(fDil m) =ᵐ[volume] dilatedScalarDatum (⇑f) m) ∧ ‖fDil m‖ = ‖f‖) ∧
            (∀ mu : Measure (ShellSequence d),
              (mu = P.toMeasure ∨ mu = P.toMeasure.map ShellField.negateSequence) →
              let sampleLaw := mu.comap (Subtype.val : A → ShellSequence d)
              let energy := fun (t : ℝ≥0) (g : L2) (j : A) => ‖S j t g‖ ^ 2
              let loss := fun (t : ℝ≥0) (m : ℕ) (j : A) => ‖fDil m‖ ^ 2 - energy t (fDil m) j
              ∀ (t : ℝ≥0), 0 < t →
                (∀ m : ℕ,
                  let T := Real.toNNReal ((3 : ℝ) ^ ((2 - gamma) * (m : ℝ))) * t
                  Integrable (energy T (fDil m)) sampleLaw ∧ Integrable (energy t f) sampleLaw ∧
                  (∫ j, energy T (fDil m) j ∂sampleLaw) = ∫ j, energy t f j ∂sampleLaw) ∧
                (∀ m, Integrable (loss t m) sampleLaw) ∧
                Tendsto (fun m => ∫ j, loss t m j ∂sampleLaw) atTop (𝓝 0)) ∧
            (‖f‖ = 1 →
              ∃ m : ℕ → ℕ, StrictMono m ∧
                ∃ B : Set (ShellSequence d), B ⊆ A ∧
                  MeasurableSet B ∧ P.toMeasure B = 1 ∧
                  ∀ j ∈ B, ∀ flow : A, (flow.1 = j ∨ flow.1 = ShellField.negateSequence j) →
                    ∀ (t : ℝ≥0), 0 < t →
                      Tendsto (fun n => ‖S flow t (fDil (m n))‖) atTop (𝓝 1))

end SpontaneousStochasticity.Interfaces.Coverage
