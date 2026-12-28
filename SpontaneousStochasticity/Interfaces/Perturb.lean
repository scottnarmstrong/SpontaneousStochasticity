module

public import SpontaneousStochasticity.Interfaces.Common
public import SpontaneousStochasticity.CutoffRegularity.LocalDepth
public import SpontaneousStochasticity.Blocks.FieldSymmetry
public import SpontaneousStochasticity.Pairing.Basic
public import SpontaneousStochasticity.Classical.CampanatoAverages
public import Homogenization.Sobolev.W1p.Definitions

/-! # Skew perturbation and local depth interfaces -/

public section

namespace SpontaneousStochasticity.Interfaces.Perturb

open Homogenization MeasureTheory
open Algsuperdiff.Frozen.Assumptions (ShellField)
open Algsuperdiff.Section4.Support
open Algsuperdiff.StochasticProcess.Common.Regularity.Campanato (triadicLatticeAt)
open scoped ENNReal NNReal Matrix.Norms.Elementwise

/-- Bounded Lipschitz domains. The boundary is locally an epigraph in
orthogonal coordinates. -/
@[expose] def isBoundedLipschitzDomain {d : ℕ} (U : Set (Vec d)) : Prop :=
  U.Nonempty ∧ IsOpen U ∧ Bornology.IsBounded U ∧
  ∀ x ∈ frontier U,
    ∃ (R : Mat d) (i : Fin d) (r : ℝ) (g : Vec d → ℝ) (L : ℝ≥0),
      R.transpose * R = 1 ∧ 0 < r ∧ LipschitzWith L g ∧ g 0 = 0 ∧
      ∀ y, ‖y‖ < r →
        (x + matVecMul R y ∈ U ↔ g (Function.update y i 0) < y i)

/-- Column divergence, using the weak derivatives of the matrix entries. -/
@[expose] def weakSkewColumnDivergence {d : ℕ} {U : Set (Vec d)}
    (H : Fin d → Fin d → W1pFunction U ∞) (x : Vec d) : Vec d :=
  fun j => ∑ i, (H i j).grad x i

/-- Move the skew term to the divergence load with the stated sign. -/
@[expose] def skewDivergenceStmt : Prop :=
  ∀ (d : ℕ) (U : Set (Vec d)), isBoundedLipschitzDomain U →
    ∀ H : Fin d → Fin d → W1pFunction U ∞,
    let h : CoeffField d := fun x i j => H i j x
    (∀ᵐ x ∂volume.restrict U, (h x).transpose = -h x) →
    ∀ (c : ℝ) (w : H1Function U),
      let divH := weakSkewColumnDivergence H
      (∀ φ : H10Function U,
        (∫ x in U, vecDot (matVecMul (h x) (w.grad x)) (φ.toH1Function.grad x)) =
          ∫ x in U, (w x - c) * vecDot (divH x) (φ.toH1Function.grad x)) ∧
      ∀ (A : CoeffField d) (F : Vec d → Vec d),
        (∀ i j, MemLpOn U ∞ (fun x => A x i j)) → MemVectorL2 U F →
        (IsDivFormWeakSolutionOn (fun x => A x + h x) U w F ↔
          IsDivFormWeakSolutionOn A U w (fun x => F x + (w x - c) • divH x))

/-- The grid majorant `Y_{m+2}`.
Subtraction in extended naturals gives the positive part. -/
@[expose] noncomputable def skewPerturbationDepth {d : ℕ} {γ cstar : ℝ}
    {P : ProbabilityMeasure (ShellSequence d)} (hP : ShellLaw d γ cstar P)
    (ν : {v : ℝ // 0 < v}) (Creg : ℝ) (m : ℤ) (ω : ShellSequence d) : ℕ∞ :=
  let β := Creg * Real.sqrt γ
  let M := ⌈((d : ℝ) + 1) * Real.log 3 / Creg⌉₊
  ⨆ l : ℕ, ⨆ y ∈ triadicLatticeAt (0 : Vec d) ((3 : ℝ) ^ (m - (l : ℤ) - 2)),
    ⨆ _ : y ∈ openCube 0 ((3 : ℝ) ^ (m + 2)),
      CutoffRegularity.localCutoffDepth hP ν (1 - β) Creg (m - (l : ℤ)) m y ω -
        ((M * l : ℕ) : ℕ∞)

/-- The scaled derivative size (H_m(h)).
The second derivative size is the Lipschitz seminorm of the first derivative
on the cube, the (C^{1,1}) convention on convex domains. -/
@[expose] noncomputable def skewPerturbationDerivativeSize {d : ℕ}
    (m : ℤ) (U : Set (Vec d)) (s : ℝ) (h : CoeffField d) : ℝ :=
  let Dh := fderivWithin ℝ h (closure U)
  s⁻¹ * ((3 : ℝ) ^ m * (⨆ x : U, ShellField.matrixDerivativeNorm (Dh x.1)) +
    (3 : ℝ) ^ (2 * m) *
      (⨆ xy : {xy : U × U // xy.1 ≠ xy.2},
        ShellField.matrixDerivativeNorm (Dh xy.1.1.1 - Dh xy.1.2.1) /
          euclideanDist xy.1.1.1 xy.1.2.1))

/-- The grid majorant is local and has exponential tails and the stated moments. -/
@[expose] def skewPerturbationDepthTailStmt : Prop :=
  ∀ (d : ℕ) [NeZero d] (cstar : ℝ), 0 < cstar →
    ∀ Creg : ℝ, Common.isCutoffPairingRegularityConstant d cstar Creg →
    ∃ γ₀ C : ℝ, 0 < γ₀ ∧ γ₀ ≤ 1 / 32 ∧
      Creg * Real.sqrt γ₀ ≤ 1 / 4 ∧ 0 < C ∧
      ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
      ∀ (P : ProbabilityMeasure (ShellSequence d)) (hP : ShellLaw d γ cstar P)
        (m : ℤ) (ν : {v : ℝ // 0 < v}),
        let β := Creg * Real.sqrt γ
        let Y := skewPerturbationDepth hP ν Creg m
        @Measurable _ _ (Shell.lowerSigma m (openCube 0 ((3 : ℝ) ^ (m + 3)))) _ Y ∧
        (∀ k : ℕ, P.toMeasure.real {ω | (k : ℕ∞) ≤ Y ω} ≤ C * Real.exp (-Creg * (k : ℝ))) ∧
        (∀ᵐ ω ∂P.toMeasure, ω ∈ OmegaReg d γ ∧ Y ω < ⊤) ∧
        ∀ p : ℝ, 1 ≤ p → γ ≤ (4 * p) ^ (-(2 : ℤ)) →
          eLpNorm (fun ω => (3 : ℝ) ^ (β * ((Y ω).toNat : ℝ)))
            (ENNReal.ofReal p) P.toMeasure ≤ ENNReal.ofReal C

/-- A common event at each fixed center bounds every signed solution and load. -/
@[expose] def perturbedHolderStmt : Prop :=
  ∀ (d : ℕ) [NeZero d] (cstar : ℝ), 0 < cstar →
    ∀ Creg : ℝ, Common.isCutoffPairingRegularityConstant d cstar Creg →
    ∃ γ₀ C : ℝ, 0 < γ₀ ∧ γ₀ ≤ 1 / 32 ∧
      Creg * Real.sqrt γ₀ ≤ 1 / 4 ∧ 0 < C ∧
      ∀ (γ : ℝ), 0 < γ → γ ≤ γ₀ →
      ∀ (P : ProbabilityMeasure (ShellSequence d)) (hP : ShellLaw d γ cstar P)
        (m : ℤ) (ν : {v : ℝ // 0 < v}) (z : Vec d),
        let s := (effectiveDiffusivity P hP m ν : ℝ)
        let β := Creg * Real.sqrt γ
        let U := openCube z ((3 : ℝ) ^ (m + 2))
        let V := openCube z ((3 : ℝ) ^ (m + 1))
        ∀ᵐ ω ∂P.toMeasure,
          let Y := skewPerturbationDepth hP ν Creg m (ShellField.translateSequence z ω)
          ω ∈ OmegaReg d γ ∧ Y < ⊤ ∧
          ∀ (sign : Bool) (h : CoeffField d) (g : Vec d → Vec d) (u : H1Function U),
            let Dh := fderivWithin ℝ h (closure U)
            ContDiffOn ℝ 1 h (closure U) →
            (∃ L : ℝ≥0, LipschitzOnWith L Dh (closure U)) →
            (∀ x ∈ closure U, (h x).transpose = -h x) →
            ContinuousOn g (closure U) →
            Pairing.pairingHolderSeminormOn (closure U) (1 - β) (HilbertVec.ofVec ∘ g) < ∞ →
            IsDivFormWeakSolutionOn
              (fun x => ν.1 • (1 : Mat d) + (if sign then (1 : ℝ) else -1) •
                Blocks.retainedShellSum m ∅ ∅ ω x + h x) U u g →
            let Z := (3 : ℝ) ^ (β * (Y.toNat : ℝ))
            let H := skewPerturbationDerivativeSize m U s h
            let osc := SpontaneousStochasticity.Classical.normalizedCubeOscillation U u.toFun
            let G := Pairing.pairingHolderSeminormOn U (1 - β) (HilbertVec.ofVec ∘ g)
            ∃ v : Vec d → ℝ, v =ᵐ[volume.restrict V] u.toFun ∧
              ENNReal.ofReal ((3 : ℝ) ^ (-β * (m : ℝ))) *
                Pairing.pairingHolderSeminormOn V (1 - β) v ≤
              ENNReal.ofReal (C * (1 + Z * H) ^ C * Z) *
                (ENNReal.ofReal ((3 : ℝ) ^ (-m) * osc) +
                 ENNReal.ofReal (s⁻¹ * (3 : ℝ) ^ ((1 - β) * (m : ℝ))) * G)

end SpontaneousStochasticity.Interfaces.Perturb
