module

public import SpontaneousStochasticity.Interfaces.Contract
public import Mathlib.Algebra.Order.Floor.Ring

/-! # Interfaces for iteration of the coupled contraction -/

public section

namespace SpontaneousStochasticity.Interfaces.Iterate

open MeasureTheory ABKHomogenization Contract

/-- The complete blocks give three successive bounds. -/
@[expose] def rateIterateStmt : Prop :=
  ∀ (d : ℕ) (cstar : ℝ) (hcstar : 0 < cstar) (hd : 2 ≤ d),
    letI : NeZero d := ⟨Nat.ne_of_gt (lt_of_lt_of_le Nat.zero_lt_two hd)⟩
    ∀ Creg : ℝ, Common.isCutoffPairingRegularityConstant d cstar Creg →
    ∃ cb C gamma0 : ℝ, 0 < cb ∧ cb ≤ 1 ∧ 0 < C ∧ 0 < gamma0 ∧ gamma0 ≤ 1 / 32 ∧
      let kappa1 := cb / Real.log 3
      0 < kappa1 ∧ kappa1 < 1 ∧
      ∀ (gamma : ℝ) (hgamma : 0 < gamma), gamma ≤ gamma0 →
        ∃ (h : ℤ) (w : ℝ),
          isContractionTuple d cstar Creg cb gamma hcstar hgamma h w ∧
          ∀ (P : ProbabilityMeasure (ShellSequence d)) (hP : ShellLaw d gamma cstar P)
            (nu : Set.Ioi (0 : ℝ)) (m : ℤ),
            let a := activeScale
              ⟨Real.sqrt (cstar / gamma), Real.sqrt_pos.2 (div_pos hcstar hgamma)⟩
              ⟨gamma, hgamma⟩ nu
            let N : ℤ := ⌊(max (m - a) 0 : ℤ) / (h : ℝ)⌋
            let V := ENNReal.ofReal (cutoffSensitivity P hP m nu) +
              ENNReal.ofReal w * Pairing.localPairingFourthMoment hP Creg m nu
            let b := 2 * (1 - cb * Real.sqrt gamma) ^ N
            let q := 2 * Real.exp cb * (3 : ℝ) ^
              (-kappa1 * gamma * (max (m - a) 0 : ℤ))
            V ≤ ENNReal.ofReal b ∧ b ≤ q ∧
              q ≤ C * ((nu : ℝ) / effectiveDiffusivity P hP m nu) ^ kappa1

/-- The normalized sensitivity and local pairing satisfy one uniform power bound. -/
@[expose] def rateSensitivityStmt : Prop :=
  ∀ (d : ℕ) (cstar : ℝ) (hd : 2 ≤ d), 0 < cstar →
    letI : NeZero d := ⟨Nat.ne_of_gt (lt_of_lt_of_le Nat.zero_lt_two hd)⟩
    ∀ Creg : ℝ, Common.isCutoffPairingRegularityConstant d cstar Creg →
    ∃ kappa1 C gamma0 : ℝ, 0 < kappa1 ∧ 0 < C ∧ 0 < gamma0 ∧ gamma0 ≤ 1 / 32 ∧
      ∀ (gamma : ℝ), 0 < gamma → gamma ≤ gamma0 →
        ∀ (P : ProbabilityMeasure (ShellSequence d)) (hP : ShellLaw d gamma cstar P)
          (m : ℤ) (nu : Set.Ioi (0 : ℝ)),
          ENNReal.ofReal (cutoffSensitivity P hP m nu) +
              ENNReal.ofReal (Real.sqrt gamma) * Pairing.localPairingFourthMoment hP Creg m nu ≤
            ENNReal.ofReal (C * ((nu : ℝ) / effectiveDiffusivity P hP m nu) ^ kappa1)

/-- The first clause of the rate proposition is precisely the rate sensitivity statement. -/
@[expose] def rateIStmt : Prop := rateSensitivityStmt

end SpontaneousStochasticity.Interfaces.Iterate
