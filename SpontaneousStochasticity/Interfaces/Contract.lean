module

public import SpontaneousStochasticity.Interfaces.Common
public import SpontaneousStochasticity.ABKHomogenization.ActiveScale
public import SpontaneousStochasticity.Pairing.RandomScore
public import Mathlib.Analysis.Calculus.Deriv.Basic

/-! # Interface for the coupled contraction -/

public section

namespace SpontaneousStochasticity.Interfaces.Contract

open MeasureTheory ABKHomogenization Common

open Homogenization Set CutoffRegularity Holdercut
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3 Algsuperdiff.Section4.Support
open Algsuperdiff.Section4.Provider.Regularity
open Algsuperdiff.StochasticProcess.Common.Regularity.Campanato
open SpontaneousStochasticity.Classical
open scoped ENNReal

/-- The sensitivity of the cutoff. The viscosity variable ranges over the positive real
axis. -/
@[expose] noncomputable def cutoffSensitivity {d : ℕ} {gamma cstar : ℝ}
    (P : ProbabilityMeasure (ShellSequence d)) (hP : ShellLaw d gamma cstar P)
    (m : ℤ) (nu : Set.Ioi (0 : ℝ)) : ℝ :=
  (nu : ℝ) *
    |derivWithin (fun v => if hv : 0 < v then
      (effectiveDiffusivity P hP m ⟨v, hv⟩ : ℝ) else 0) (Set.Ioi 0) nu| /
    effectiveDiffusivity P hP m nu

/-- The block witnesses at fixed disorder. The contraction is uniform in the
viscosity and starting scale. -/
@[expose] def isContractionTuple (d : ℕ) (cstar Creg cb gamma : ℝ)
    (hcstar : 0 < cstar) (hgamma : 0 < gamma) (h : ℤ) (w : ℝ) : Prop :=
  cb * (Real.sqrt gamma)⁻¹ ≤ (h : ℝ) ∧ (h : ℝ) ≤ (Real.sqrt gamma)⁻¹ ∧
  cb * Real.sqrt gamma ≤ w ∧ w ≤ Real.sqrt gamma ∧
  ∀ (P : ProbabilityMeasure (ShellSequence d)) (hP : ShellLaw d gamma cstar P)
    (nu : Set.Ioi (0 : ℝ)) (m : ℤ),
    activeScale ⟨Real.sqrt (cstar / gamma), Real.sqrt_pos.2 (div_pos hcstar hgamma)⟩
      ⟨gamma, hgamma⟩ nu ≤ m →
    ENNReal.ofReal (cutoffSensitivity P hP (m + h) nu) +
        ENNReal.ofReal w * Pairing.localPairingFourthMoment hP Creg (m + h) nu ≤
      ENNReal.ofReal (1 - cb * Real.sqrt gamma) *
        (ENNReal.ofReal (cutoffSensitivity P hP m nu) +
          ENNReal.ofReal w * Pairing.localPairingFourthMoment hP Creg m nu)

/-- A common block width and weight give the contraction at every active scale. -/
@[expose] def contractionStmt : Prop :=
  ∀ (d : ℕ) (cstar : ℝ) (hcstar : 0 < cstar) (hd : 2 ≤ d),
    letI : NeZero d := ⟨Nat.ne_of_gt (lt_of_lt_of_le Nat.zero_lt_two hd)⟩
    ∀ Creg : ℝ, isCutoffPairingRegularityConstant d cstar Creg →
    ∃ cb gamma0 : ℝ, 0 < cb ∧ cb ≤ 1 ∧ 0 < gamma0 ∧ gamma0 ≤ 1 / 32 ∧
      ∀ (gamma : ℝ) (hgamma : 0 < gamma), gamma ≤ gamma0 →
        ∃ (h : ℤ) (w : ℝ), isContractionTuple d cstar Creg cb gamma hcstar hgamma h w

end SpontaneousStochasticity.Interfaces.Contract
