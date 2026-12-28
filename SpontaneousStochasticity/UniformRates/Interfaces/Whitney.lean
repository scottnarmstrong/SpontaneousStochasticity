module

public import SpontaneousStochasticity.UniformRates.Interfaces.Rates
public import SpontaneousStochasticity.PairingScaling.Normalize
public import SpontaneousStochasticity.Interfaces.Dirmean
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-! # Localization by distance to the boundary in Proposition 2.5 -/

public section

namespace SpontaneousStochasticity.UniformRates

open Algsuperdiff.Frozen.Assumptions Homogenization MeasureTheory Resolvent Set
open DivergenceFormProcess.Form ZeroTraceSobolev
open scoped ENNReal

variable {d : ℕ}

/-- The product over the faces, rising from zero at distance four cell
lengths to one at distance five cell lengths. -/
@[expose] noncomputable def faceCutoff (M : ℕ+) (n : ℤ) (x : Vec d) : ℝ :=
  let b := (3 : ℝ) ^ (M : ℕ) / 2
  ∏ i : Fin d, Real.smoothTransition ((3 : ℝ) ^ (-n) * (b - x i) - 4) *
    Real.smoothTransition ((3 : ℝ) ^ (-n) * (b + x i) - 4)

/-- Proposition 2.5, boundary decomposition. Consecutive face cutoffs
localize the lattice partition to strips. The identity holds for any
integrable density, with an absolutely summable sequence of layer integrals. -/
@[expose] def whitneyPartitionStmt : Prop :=
  ∀ (d : ℕ), 2 ≤ d → ∃ D : ℝ, 0 < D ∧
    ∀ M : ℕ+,
      let Q := openCube (0 : Vec d) ((3 : ℝ) ^ (M : ℕ))
      let n (i : ℕ) : ℤ := ((M : ℕ) : ℤ) - 2 - i
      let z (i : ℕ) (k : Fin d → ℤ) : Vec d :=
        fun l => (3 : ℝ) ^ (n i - 1) * (k l : ℝ)
      let W (i : ℕ) (k : Fin d → ℤ) := openCube (z i k) ((3 : ℝ) ^ n i)
      ∃ (χ : ℕ → Vec d → ℝ) (Z : ℕ → Finset (Fin d → ℤ)),
        let φ (i : ℕ) (k : Fin d → ℤ) (x : Vec d) :=
          (faceCutoff M (n i) x - faceCutoff M (n i + 1) x) * χ i (x - z i k)
        (∀ i, Interfaces.Dirmean.isDirichletCellBump (n i) D (χ i)) ∧
        (∀ i k, k ∈ Z i ↔ φ i k ≠ 0) ∧
        (∀ i, ((Z i).card : ℝ) * (volume (openCube (0 : Vec d) ((3 : ℝ) ^ n i))).toReal ≤
          D * (3 : ℝ) ^ (n i - ((M : ℕ) : ℤ)) * (volume Q).toReal) ∧
        (∀ i, ∀ k ∈ Z i, openCube (z i k) ((3 : ℝ) ^ (n i + 1)) ⊆ Q ∧
          ContDiff ℝ 1 (φ i k) ∧ HasCompactSupport (φ i k) ∧ tsupport (φ i k) ⊆ W i k ∧
          (∀ x, 0 ≤ φ i k x) ∧ PairingScaling.pairingTestSize (n i) (φ i k) ≤ ENNReal.ofReal D) ∧
        (∀ x ∈ Q, HasSum (fun i => ∑ k ∈ Z i, φ i k x) 1) ∧
        ∀ w : Vec d → ℝ, IntegrableOn w Q →
          HasSum (fun i => ∑ k ∈ Z i, ∫ x in W i k, φ i k x * w x) (∫ x in Q, w x)

/-- Proposition 2.5, estimate on one cell. The measurable majorant covers
all unit loads on one event. The outer cube needs just one extra scale. -/
@[expose] def whitneyCellStmt : Prop :=
  ∀ (d : ℕ) [NeZero d], 2 ≤ d → ∀ (cstar : ℝ) (hc : 0 < cstar),
    let Creg := regularityConstant d cstar hc
    ∃ γ₀ : ℝ, 0 < γ₀ ∧ ∃ hcap : γ₀ ≤ 1 / 32,
      ∀ (γ : ℝ) (hg : 0 < γ) (hs : γ ≤ γ₀),
        let β := Creg * Real.sqrt γ
        β ≤ 1 / 4 ∧
        ∀ (M : ℕ+) (l : Ioi (0 : ℝ)), ∃ K : ℝ, 0 < K ∧
          ∀ (lam : Ioi (0 : ℝ)), l ≤ lam →
          ∀ (P : ProbabilityMeasure (ShellSequence d)) (hP : ShellLaw d γ cstar P)
            (ν : Ioi (0 : ℝ)), ν.1 ≤ 1 →
          ∀ (n : ℤ) (z : Vec d),
            let r := (3 : ℝ) ^ (M : ℕ)
            let Q := openCube (0 : Vec d) r
            let W := openCube z ((3 : ℝ) ^ n)
            let s := (effectiveDiffusivity P hP n ν).1
            let R (j : ShellSequence d) (f : UnitLoad Q) :=
              killedResolventOnSamples ⟨hg, hs.trans hcap⟩ j 0 r ν.2 lam.2.le f.1.1
            n + 2 ≤ ((M : ℕ) : ℤ) → openCube z ((3 : ℝ) ^ (n + 1)) ⊆ Q →
            ∀ (φ : Vec d → ℝ) (D : ℝ), 0 < D → ContDiff ℝ 1 φ → HasCompactSupport φ →
              tsupport φ ⊆ W → PairingScaling.pairingTestSize n φ ≤ ENNReal.ofReal D →
              ∃ Y : ShellSequence d → ℝ≥0∞, Measurable Y ∧
                (∀ᵐ j ∂P.toMeasure, ∀ f g : UnitLoad Q,
                  ENNReal.ofReal |∫ x in W, φ x * (ν.1 * inner ℝ
                    (gradient (R (ShellField.negateSequence j) g) x)
                    (gradient (R j f) x))| ≤ Y j) ∧
                (∫⁻ j, Y j ∂P.toMeasure) ≤
                  ENNReal.ofReal (K * D * (volume W).toReal * (3 : ℝ) ^ (-2 * β * (n : ℝ)) * s) *
                    Pairing.localPairingFourthMoment hP Creg n ν

end SpontaneousStochasticity.UniformRates
