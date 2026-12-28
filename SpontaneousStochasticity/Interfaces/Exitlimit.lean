module

public import SpontaneousStochasticity.Interfaces.Event
public import SpontaneousStochasticity.Statements.Defs.IsViscousPathFamily

/-! # Interface for centered exits of the limit path law -/

public section

namespace SpontaneousStochasticity.Interfaces.Exitlimit

open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section5.Support
open Filter Homogenization MarkovProcess MeasureTheory
open scoped ENNReal NNReal

/-- The inviscid exponent. -/
@[expose] noncomputable def inviscidExitExponent (cstar gamma : ℝ) (m : ℤ) (t : ℝ≥0) : ℝ :=
  (Real.sqrt (cstar / gamma))⁻¹ *
    Real.rpow (Real.rpow 3 ((2 - gamma) * (m : ℝ)) / t) (1 / (1 - gamma))

/-- On the common centered dyadic exit event, the displacement bound passes to the limit. -/
@[expose] def tailsIiiStmt : Prop :=
  ∀ (d : ℕ) (hd : 2 ≤ d), ∀ (cstar : ℝ), 0 < cstar →
    ∃ gamma0 : {g : ℝ // 0 < g ∧ g ≤ (1 : ℝ) / 32},
      ∀ (gamma : ℝ) (hgamma : 0 < gamma ∧ gamma ≤ gamma0.1)
        (P : ProbabilityMeasure (ShellSequence d)) (hP : ShellLaw d gamma cstar P),
        let hg : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32 :=
          ⟨hgamma.1, hgamma.2.trans gamma0.2.2⟩
        ∀ (viscous : OmegaReg d gamma → {v : ℝ // 0 < v} → Vec d → PathLaw d),
          (∀ j nu, IsViscousPathFamily hg j nu (viscous j nu)) →
          ∀ (A : Set (ShellSequence d)) (hAreg : A ⊆ OmegaReg d gamma)
            (L : A → Vec d → PathLaw d) (hL : IsInviscidLimitFamily P viscous A hAreg L)
            (delta Creg C0 ep c : ℝ), 0 < c →
            let S := Event.centeredDyadicExitThreshold P hP delta Creg C0 ep
            ∀ (D : ℤ → ℕ+ → Set (ShellSequence d)),
              (∀ m l, Event.isCenteredExitEvent hd hg cstar c P m l (S m l) (D m l)) →
              A ⊆ (⋂ m : ℤ, ⋂ l : ℕ+, D m l) →
            ∀ (j : A) (m : ℤ) (t : ℝ≥0), 0 < t →
              let b := inviscidExitExponent cstar gamma m t
              Event.limitThresholdLiminf S m j.1 < ENNReal.ofReal b →
              ∀ x ∈ openCube (0 : Vec d) ((3 : ℝ) ^ (m - 1)), ∀ (negative : Bool),
                let j' : A := if negative then ⟨ShellField.negateSequence j.1, (hL.1 j.1).2 j.2⟩ else j
                (L j' x).toMeasure
                  {w | ∃ s : ℝ≥0, s ≤ t ∧ Real.sqrt d * (3 : ℝ) ^ m < euclideanNorm (w s - x)} ≤
                    ENNReal.ofReal (Real.exp (-c * b))

end SpontaneousStochasticity.Interfaces.Exitlimit
