module

public import SpontaneousStochasticity.Interfaces.Closed
public import SpontaneousStochasticity.Statements.Defs.HasSobolevNormLE
public import Algsuperdiff.Section4.Provider.ExcessDecay.OddReflectionGlue

/-! # Interfaces for the conditional operator rate -/

public section

namespace SpontaneousStochasticity.Interfaces.Smoothrate

open Homogenization MeasureTheory Resolvent Closed Filter
open DivergenceFormProcess.Form.ZeroTraceSobolev
open Algsuperdiff.Section4.Provider.ExcessDecay
open scoped ENNReal BigOperators

/-- The sum of the two zero-extension Sobolev norms, represented by two finite
bounds with the specified total budget. -/
@[expose] def operatorSmoothingBound {d : ℕ} {Q : Set (Vec d)}
    (u v : ScalarL2 Q) (bound : ℝ) : Prop :=
  ∃ Cu Cv : ℝ,
    HasSobolevNormLE (5 / 8) (zeroExtend Q u) Cu ∧
    HasSobolevNormLE (5 / 8) (zeroExtend Q v) Cv ∧ Cu + Cv ≤ bound

/-- The two clauses of the unit-discount smoothing hypothesis for the
same prescribed bound `A`. -/
@[expose] def operatorSmoothingAt {d : ℕ} [NeZero d] {gamma : ℝ}
    (hg : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32) (j : OmegaReg d gamma) (M : ℕ+)
    (R : ScalarL2 (openCube (0 : Vec d) ((3 : ℝ) ^ (M : ℕ))) →L[ℝ]
      ScalarL2 (openCube (0 : Vec d) ((3 : ℝ) ^ (M : ℕ)))) (A : ℝ) : Prop :=
  let z : Vec d := 0
  let r := (3 : ℝ) ^ (M : ℕ)
  let Q := openCube z r
  (∀ (i : ℕ) (nu : Set.Ioi (0 : ℝ)),
    (nu : ℝ) ∈ Set.Icc ((2 : ℝ) ^ (-(i : ℤ) - 1)) ((2 : ℝ) ^ (-(i : ℤ))) →
    ∀ f : ScalarL2 Q,
      operatorSmoothingBound
        (toL2 (killedResolvent hg j z r nu.property zero_le_one f))
        (toL2 (killedResolvent hg (killedNegateSample j) z r nu.property zero_le_one f))
        (A * (1 + (i : ℝ)) ^ 2 * ‖f‖)) ∧
  ∀ f : ScalarL2 Q, operatorSmoothingBound (R f) (ContinuousLinearMap.adjoint R f) (A * ‖f‖)

/-- The operator smoothing hypothesis for the fixed signed sample, cube, and
unit-discount limit. -/
@[expose] def isOperatorSmoothing {d : ℕ} [NeZero d] {gamma : ℝ}
    (hg : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32) (j : OmegaReg d gamma) (M : ℕ+)
    (R : ScalarL2 (openCube (0 : Vec d) ((3 : ℝ) ^ (M : ℕ))) →L[ℝ]
      ScalarL2 (openCube (0 : Vec d) ((3 : ℝ) ^ (M : ℕ)))) : Prop :=
  ∃ A : ℝ, 0 ≤ A ∧ operatorSmoothingAt hg j M R A

/-- The defining condition uses the same finite bound at positive viscosities and at zero. -/
@[expose] def smoothingStmt : Prop :=
  ∀ (d : ℕ) (hd : 2 ≤ d) (gamma : ℝ) (hg : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32),
    letI : NeZero d := ⟨Nat.ne_of_gt (lt_of_lt_of_le Nat.zero_lt_two hd)⟩
    ∀ (j : OmegaReg d gamma) (M : ℕ+),
      let Q := openCube (0 : Vec d) ((3 : ℝ) ^ (M : ℕ))
      ∀ R : ScalarL2 Q →L[ℝ] ScalarL2 Q,
        isOperatorSmoothing hg j M R ↔ ∃ A : ℝ, 0 ≤ A ∧ operatorSmoothingAt hg j M R A

/-- The normalized indicator of one cell of the triadic partition. -/
@[expose] noncomputable def operatorCellIndicator {d : ℕ} (M : ℕ+) (ell : ℕ)
    (n : Fin d → Fin (3 ^ ell)) : ScalarL2 (openCube (0 : Vec d) ((3 : ℝ) ^ (M : ℕ))) := by
  let r := (3 : ℝ) ^ (M : ℕ)
  let delta := (3 : ℝ) ^ (((M : ℕ) : ℤ) - (ell : ℤ))
  let Q := openCube (0 : Vec d) r
  let z : Vec d := fun i => ((n i : ℕ) + (1 / 2 : ℝ)) * delta - r / 2
  let D := openCube z delta
  letI : IsFiniteMeasure (volume.restrict Q) :=
    (killed_openCube_domain (0 : Vec d) r).isFiniteMeasure_restrict_volume
  let a := (delta ^ d) ^ (-1 / 2 : ℝ)
  let f := D.indicator (fun _ => a)
  have hD : MeasurableSet D := (killed_openCube_domain z delta).isOpen.measurableSet
  have hf : MemLp f 2 (volume.restrict Q) := by
    exact (memLp_const a).indicator hD
  exact hf.toLp f

/-- The compressed matrix estimate defining the probability-one subevent. -/
@[expose] def isOperatorRateEvent {d : ℕ} [NeZero d] {gamma : ℝ}
    (hg : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32)
    (P : ProbabilityMeasure (ShellSequence d)) (kappa : ℝ)
    (Ecc Eop : Set (ShellSequence d)) : Prop :=
  MeasurableSet Eop ∧ P.toMeasure Eop = 1 ∧ Eop ⊆ Ecc ∧
    ∀ (j : OmegaReg d gamma), j.1 ∈ Eop →
      ∀ (M : ℕ+) (adjoint : Bool),
        let j' := if adjoint then killedNegateSample j else j
        let z : Vec d := 0
        let r := (3 : ℝ) ^ (M : ℕ)
        let Q := openCube z r
        ∀ (R : ScalarL2 Q →L[ℝ] ScalarL2 Q),
          isStrongKilledResolventLimit hg j' z r ⟨1, zero_lt_one⟩ R →
          let Z (i : ℕ) : ℝ≥0∞ :=
            ⨆ ell : ℕ,
              ⨆ _ : (3 : ℝ) ^ (-(ell : ℤ) - 1) < (2 : ℝ) ^ (-kappa * (i : ℝ) / (6 * (d : ℝ))),
              ⨆ _ : (2 : ℝ) ^ (-kappa * (i : ℝ) / (6 * (d : ℝ))) ≤ (3 : ℝ) ^ (-(ell : ℤ)),
              ⨆ nu : Set.Ioi (0 : ℝ), ⨆ _ : (nu : ℝ) ≤ (2 : ℝ) ^ (-(i : ℤ)),
                ENNReal.ofReal
                  (∑ a : Fin d → Fin (3 ^ ell), ∑ b : Fin d → Fin (3 ^ ell),
                    let f := operatorCellIndicator M ell b
                    let g := operatorCellIndicator M ell a
                    |inner ℝ g (toL2 (killedResolvent hg j' z r nu.property zero_le_one f) - R f)|)
          (∀ᶠ i : ℕ in atTop, Z i ≤ ENNReal.ofReal ((2 : ℝ) ^ (-kappa * (i : ℝ) / 4))) ∧
          ∃ Zstar : ℝ, 0 ≤ Zstar ∧ ∀ i : ℕ,
            Z i ≤ ENNReal.ofReal (Zstar * (2 : ℝ) ^ (-kappa * (i : ℝ) / 4))

/-- The event for the compressed estimates is available before the smoothing
premise. -/
@[expose] def operatorRateEventStmt : Prop :=
  ∀ (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ), 0 < cstar →
    letI : NeZero d := ⟨Nat.ne_of_gt (lt_of_lt_of_le Nat.zero_lt_two hd)⟩
    ∀ kappa : ℝ, Common.isResolventRateExponent d cstar kappa →
      ∃ gamma0 : ℝ, 0 < gamma0 ∧ gamma0 ≤ 1 / 32 ∧
      ∀ (gamma : ℝ) (hg : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32), gamma ≤ gamma0 →
        ∀ (P : ProbabilityMeasure (ShellSequence d)), ShellLaw d gamma cstar P →
        ∀ Ecc, isClosedCubeEvent hd hg P Ecc →
          ∃ Eop, isOperatorRateEvent hg P kappa Ecc Eop

/-- On one full subevent, unit-discount smoothing implies the operator rate at every
discount. -/
@[expose] def operatorRateStmt : Prop :=
  ∀ (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ), 0 < cstar →
    letI : NeZero d := ⟨Nat.ne_of_gt (lt_of_lt_of_le Nat.zero_lt_two hd)⟩
    ∀ kappa : ℝ, Common.isResolventRateExponent d cstar kappa →
      ∃ gamma0 : ℝ, 0 < gamma0 ∧ gamma0 ≤ 1 / 32 ∧
      ∀ (gamma : ℝ) (hg : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32), gamma ≤ gamma0 →
        ∀ (P : ProbabilityMeasure (ShellSequence d)), ShellLaw d gamma cstar P →
        ∀ Ecc, isClosedCubeEvent hd hg P Ecc →
          ∃ Eop, isOperatorRateEvent hg P kappa Ecc Eop ∧
            ∀ (j : OmegaReg d gamma), j.1 ∈ Eop →
              ∀ (M : ℕ+) (adjoint : Bool),
                let j' := if adjoint then killedNegateSample j else j
                let z : Vec d := 0
                let r := (3 : ℝ) ^ (M : ℕ)
                let Q := openCube z r
                ∀ (R : ScalarL2 Q →L[ℝ] ScalarL2 Q),
                  isStrongKilledResolventLimit hg j' z r ⟨1, zero_lt_one⟩ R →
                  isOperatorSmoothing hg j' M R →
                  ∀ (lam : Set.Ioi (0 : ℝ)) (S : ScalarL2 Q →L[ℝ] ScalarL2 Q),
                    isStrongKilledResolventLimit hg j' z r lam S →
                    ∃ C : ℝ, 0 ≤ C ∧
                      ∀ (nu : Set.Ioi (0 : ℝ)), (nu : ℝ) ≤ 1 →
                        ∀ f : ScalarL2 Q,
                          ‖toL2 (killedResolvent hg j' z r nu.property lam.property.le f) - S f‖ ≤
                            C * (nu : ℝ) ^ (kappa / (24 * (d : ℝ))) * ‖f‖

end SpontaneousStochasticity.Interfaces.Smoothrate
