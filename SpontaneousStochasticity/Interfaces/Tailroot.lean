module

public import SpontaneousStochasticity.Statements.Defs.IsViscousPathFamily
public import SpontaneousStochasticity.Statements.Defs.ShellLaw
public import SpontaneousStochasticity.Statements.Defs.IsInviscidLimitFamily
public import SpontaneousStochasticity.Statements.Defs.InviscidSpreadingLength
public import SpontaneousStochasticity.Statements.Defs.AnnealedPathLaw
public import Homogenization.Ambient.Euclidean
public import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLog
public import Mathlib.Order.LiminfLimsup

/-! # Source interfaces for Tailroot -/

public section

namespace SpontaneousStochasticity.Interfaces.Tailroot

open Algsuperdiff.Frozen.Assumptions Filter Homogenization MarkovProcess MeasureTheory
open scoped ENNReal NNReal

/-- Two-sided annealed tails and a common quenched upper-tail event. -/
@[expose] def tailsStmt : Prop :=
  ∀ (d : ℕ), 2 ≤ d → ∀ (cstar : ℝ) (hcstar : 0 < cstar),
    ∃ (gamma0 : {g : ℝ // 0 < g ∧ g ≤ (1 : ℝ) / 32}) (c C : ℝ), 0 < c ∧ 0 < C ∧
      ∀ (gamma : ℝ) (hgamma : 0 < gamma ∧ gamma ≤ gamma0.1)
        (P : ProbabilityMeasure (ShellSequence d)), ShellLaw d gamma cstar P →
        let hg : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32 :=
          ⟨hgamma.1, hgamma.2.trans gamma0.2.2⟩
        ∀ (viscous : OmegaReg d gamma → {v : ℝ // 0 < v} → Vec d → PathLaw d),
          (∀ j nu, IsViscousPathFamily hg j nu (viscous j nu)) →
          ∀ (A : Set (ShellSequence d)) (hAreg : A ⊆ OmegaReg d gamma)
            (L : A → Vec d → PathLaw d) (hL : IsInviscidLimitFamily P viscous A hAreg L),
            let q := (2 - gamma) / (1 - gamma)
            ∃ hMeas : @Measurable _ _ inferInstance (borel (PathLaw d)) (Function.uncurry L),
            let avg := annealedPathLaw P hL.2.1 hL.2.2.1 L hMeas
            (∀ t : ℝ≥0, 0 < t → ∀ e : Vec d, euclideanNorm e = 1 → ∀ r : ℝ, 1 ≤ r →
              let probability := avg.toMeasure
                {w : ContinuousPath (Vec d) |
                  r * inviscidSpreadingLength hg hcstar t < vecDot e (w t)}
              ENNReal.ofReal (Real.exp (-C * Real.rpow r q)) ≤ probability ∧
              probability ≤ ENNReal.ofReal (C * Real.exp (-c * Real.rpow r q))) ∧
            ∃ B : Set (ShellSequence d), ∃ hBA : B ⊆ A,
              MeasurableSet B ∧ P.toMeasure B = 1 ∧
              ∀ j, ∀ hj : j ∈ B,
                let sample : A := ⟨j, hBA hj⟩
                ∀ (x : Vec d) (t : ℝ≥0), 0 < t →
                  Filter.limsup (fun r : ℝ =>
                    (Real.rpow r (-q) : EReal) *
                      ENNReal.log ((L sample x).toMeasure {w : ContinuousPath (Vec d) |
                        r * inviscidSpreadingLength hg hcstar t < euclideanNorm (w t - x)}))
                    atTop ≤ ((-c) : EReal)

/-- The annealed marginals obey triadic dilation. -/
@[expose] def tailsIiStmt : Prop :=
  ∀ (d : ℕ), 2 ≤ d → ∀ (cstar : ℝ), 0 < cstar →
    ∃ gamma0 : {g : ℝ // 0 < g ∧ g ≤ (1 : ℝ) / 32},
      ∀ (gamma : ℝ) (hgamma : 0 < gamma ∧ gamma ≤ gamma0.1)
        (P : ProbabilityMeasure (ShellSequence d)), ShellLaw d gamma cstar P →
        let hg : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32 :=
          ⟨hgamma.1, hgamma.2.trans gamma0.2.2⟩
        ∀ (viscous : OmegaReg d gamma → {v : ℝ // 0 < v} → Vec d → PathLaw d),
          (∀ j nu, IsViscousPathFamily hg j nu (viscous j nu)) →
          ∀ (A : Set (ShellSequence d)) (hAreg : A ⊆ OmegaReg d gamma)
            (L : A → Vec d → PathLaw d) (hL : IsInviscidLimitFamily P viscous A hAreg L)
            (hMeas : @Measurable _ _ inferInstance (borel (PathLaw d)) (Function.uncurry L)),
            let avg := annealedPathLaw P hL.2.1 hL.2.2.1 L hMeas
            ∀ (m : ℤ) (t : ℝ≥0), 0 < t →
              let scaledTime := Real.toNNReal (Real.rpow 3 ((2 - gamma) * (m : ℝ)) * t)
              avg.toMeasure.map (fun w => w scaledTime) =
                avg.toMeasure.map (fun w => ((3 : ℝ) ^ m) • w t)

/-- One full-measure event serves all starts and positive times.
For an arbitrary selection carrier `A`, use the intersection with the
sign-invariant exit event. -/
@[expose] def tailsQuenchedUpperStmt : Prop :=
  ∀ (d : ℕ), 2 ≤ d → ∀ (cstar : ℝ) (hcstar : 0 < cstar),
    ∃ (gamma0 : {g : ℝ // 0 < g ∧ g ≤ (1 : ℝ) / 32}) (c : ℝ), 0 < c ∧
      ∀ (gamma : ℝ) (hgamma : 0 < gamma ∧ gamma ≤ gamma0.1)
        (P : ProbabilityMeasure (ShellSequence d)), ShellLaw d gamma cstar P →
        let hg : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32 :=
          ⟨hgamma.1, hgamma.2.trans gamma0.2.2⟩
        ∀ (viscous : OmegaReg d gamma → {v : ℝ // 0 < v} → Vec d → PathLaw d),
          (∀ j nu, IsViscousPathFamily hg j nu (viscous j nu)) →
          ∀ (A : Set (ShellSequence d)) (hAreg : A ⊆ OmegaReg d gamma)
            (L : A → Vec d → PathLaw d), IsInviscidLimitFamily P viscous A hAreg L →
            ∃ B : Set (ShellSequence d), ∃ hBA : B ⊆ A,
              SignInvariant B ∧ MeasurableSet B ∧ P.toMeasure B = 1 ∧
              ∀ j, ∀ hj : j ∈ B,
                ∀ (x : Vec d) (t : ℝ≥0), 0 < t →
                  let q := (2 - gamma) / (1 - gamma)
                  Filter.limsup (fun r : ℝ =>
                    (Real.rpow r (-q) : EReal) *
                      ENNReal.log ((L ⟨j, hBA hj⟩ x).toMeasure
                        {w | r * inviscidSpreadingLength hg hcstar t < euclideanNorm (w t - x)}))
                    atTop ≤ ((-c) : EReal)

end SpontaneousStochasticity.Interfaces.Tailroot
