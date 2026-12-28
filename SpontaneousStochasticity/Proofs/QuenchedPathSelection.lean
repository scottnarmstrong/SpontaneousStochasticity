module

public import SpontaneousStochasticity.Interfaces.Pathmod
public import SpontaneousStochasticity.Interfaces.Contract
public import SpontaneousStochasticity.Statements.Defs.IsViscousPathFamily
public import SpontaneousStochasticity.Statements.Defs.ShellLaw
public import SpontaneousStochasticity.Statements.Defs.SignInvariant
public import MarkovProcess.Feller.Semigroup
public import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
import SpontaneousStochasticity.Deductions.Results.Main

/-! # Proof of quenched path selection and spontaneous stochasticity -/

public section

namespace SpontaneousStochasticity.Proofs

open Homogenization MarkovProcess MeasureTheory
open scoped NNReal

/-- The unconditional proof of `quenchedPathSelection`. -/
theorem quenchedPathSelection (d : ℕ) (_hd : 2 ≤ d) (cstar : ℝ) (_hcstar : 0 < cstar) :
    letI : MetricSpace (ContinuousPath (Vec d)) :=
      TopologicalSpace.metrizableSpaceMetric _
    ∃ gamma0 : {g : ℝ // 0 < g ∧ g ≤ (1 : ℝ) / 32},
      ∀ (gamma : ℝ) (hgamma : 0 < gamma ∧ gamma ≤ gamma0.1)
        (P : ProbabilityMeasure (ShellSequence d)), ShellLaw d gamma cstar P →
        ∃ viscous : OmegaReg d gamma → {v : ℝ // 0 < v} → Vec d → PathLaw d,
          (∀ j nu, IsViscousPathFamily ⟨hgamma.1, hgamma.2.trans gamma0.2.2⟩
            j nu (viscous j nu)) ∧
          ∃ (A : Set (ShellSequence d)) (hAreg : A ⊆ OmegaReg d gamma)
            (L : A → Vec d → PathLaw d),
            SignInvariant A ∧ MeasurableSet A ∧ P.toMeasure A = 1 ∧
            @Measurable _ _ inferInstance (borel (PathLaw d)) (Function.uncurry L) ∧
            ∀ j : A,
              Continuous (L j) ∧
              (∃ K : SubMarkovKernelSemigroup (Vec d),
                IsStrongMarkovPathFamily (L j) K ∧ K.IsFellerKernelSemigroup) ∧
              (∀ E : Set (Vec d), IsCompact E →
                ∀ eps : ℝ, 0 < eps → ∃ delta : ℝ, 0 < delta ∧
                  ∀ nu : {v : ℝ // 0 < v}, nu.1 < delta → ∀ x ∈ E,
                    levyProkhorovDist (viscous ⟨j.1, hAreg j.2⟩ nu x).toMeasure
                      (L j x).toMeasure < eps) ∧
              (∀ (x : Vec d) (T : ℝ≥0), 0 < T →
                ∀ w : C(Set.Icc (0 : ℝ≥0) T, Vec d),
                  (L j x).toMeasure
                    {p | ∀ t : Set.Icc (0 : ℝ≥0) T, p t.1 = w t} = 0) ∧
              ∀ x y : Vec d,
                (L j x).toMeasure {w | ∃ s : ℝ≥0, 0 < s ∧ w s = y} = 0 :=
  SpontaneousStochasticity.Deductions.Results.quenchedPathSelection d _hd cstar _hcstar

end SpontaneousStochasticity.Proofs
