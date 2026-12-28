module

public import SpontaneousStochasticity.Statements.Defs.AnnealedPathLaw
public import SpontaneousStochasticity.Statements.Defs.IsInviscidLimitFamily
public import SpontaneousStochasticity.Statements.Defs.IsViscousPathFamily
public import SpontaneousStochasticity.Statements.Defs.ShellLaw
public import Homogenization.Ambient.Euclidean

/-! # Interface for the annealed displacement lower bound -/

public section

namespace SpontaneousStochasticity.Interfaces.Chain

open Homogenization MeasureTheory
open scoped ENNReal NNReal

/-- The annealed displacement has an exponential directional lower bound. -/
@[expose] def tailsIvStmt : Prop :=
  ∀ (d : ℕ), 2 ≤ d → ∀ (cstar : ℝ), 0 < cstar →
    ∃ (gamma0 : {g : ℝ // 0 < g ∧ g ≤ (1 : ℝ) / 32}) (C b0 v : ℝ),
      0 < C ∧ 0 < b0 ∧ 0 < v ∧
      ∀ (gamma : ℝ) (hgamma : 0 < gamma ∧ gamma ≤ gamma0.1)
        (P : ProbabilityMeasure (ShellSequence d)), ShellLaw d gamma cstar P →
        let hg : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32 :=
          ⟨hgamma.1, hgamma.2.trans gamma0.2.2⟩
        ∀ (viscous : OmegaReg d gamma → {v : ℝ // 0 < v} → Vec d → PathLaw d),
          (∀ j nu, IsViscousPathFamily hg j nu (viscous j nu)) →
          ∀ (A : Set (ShellSequence d)) (hAreg : A ⊆ OmegaReg d gamma)
            (L : A → Vec d → PathLaw d) (hL : IsInviscidLimitFamily P viscous A hAreg L)
            (hMeas : @Measurable _ _ inferInstance (borel (PathLaw d)) (Function.uncurry L)),
            let D := Real.sqrt (cstar / gamma)
            let avg := annealedPathLaw P hL.2.1 hL.2.2.1 L hMeas
            ∀ (e : Vec d), euclideanNorm e = 1 → ∀ T : ℝ≥0, b0 ≤ D * T →
              ENNReal.ofReal (Real.exp (-C * D * T)) ≤
                avg.toMeasure {w | v * D * T ≤ vecDot e (w T)}

end SpontaneousStochasticity.Interfaces.Chain
