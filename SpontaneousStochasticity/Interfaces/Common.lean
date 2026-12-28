module

public import SpontaneousStochasticity.ABKHomogenization.ActiveScale
public import SpontaneousStochasticity.Blocks.Fields
public import SpontaneousStochasticity.Blocks.RetainedSums
public import SpontaneousStochasticity.CutoffRegularity.Regularity
public import SpontaneousStochasticity.Grad.PotentialSpace
public import SpontaneousStochasticity.Resolvent.Killed.SampleExtension
public import Mathlib.Data.PNat.Basic

/-! # Constants shared by the cutoff, block and rate interfaces

The regularity witness is a projection of `CutoffRegularity.cutoff_regularity`.
The block-energy witnesses are those of `Energy.blockEnergyStmt`, and the
resolvent-rate exponent is the witness of `Bilinear.rateIIStmt`.
-/

public section

namespace SpontaneousStochasticity.Interfaces.Common

open Homogenization MeasureTheory Set CutoffRegularity Holdercut Resolvent
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3 Algsuperdiff.Section4.Support
open Algsuperdiff.Section4.Provider.Regularity
open Algsuperdiff.StochasticProcess.Common.Regularity.Campanato
open DivergenceFormProcess.Form.ZeroTraceSobolev
open SpontaneousStochasticity.Classical
open scoped ENNReal

/-- The witness property of the paper's fixed Hölder constant. Its existence is the
corresponding projection of `CutoffRegularity.cutoff_regularity`. -/
@[expose] def isCutoffPairingRegularityConstant (d : ℕ) [NeZero d] (cstar Creg : ℝ) : Prop :=
    ∃ (kC : ℕ) (C1 gamma0 : ℝ), 11 ≤ kC ∧ 2 ≤ C1 ∧ 1 ≤ Creg ∧
      0 < gamma0 ∧ ∃ hgamma0 : gamma0 ≤ 1 / 32, Creg * Real.sqrt gamma0 ≤ 1 / 4 ∧
      ∀ {gamma : ℝ} {P : ProbabilityMeasure (ShellSequence d)}
        (hP : ShellLaw d gamma cstar P) (hgamma : gamma ≤ gamma0)
        (m : ℤ) (y : Vec d) (nu : {v : ℝ // 0 < v}) (alpha : ℝ),
        0 < alpha → alpha ≤ 1 - Creg * Real.sqrt gamma →
          let hg : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32 :=
            ⟨(CoarseObservables.cutoffABKModel P hP nu).shellPrefix.gamma_pos,
              hgamma.trans hgamma0⟩
          let X := literalCutoffDepth hP nu C1 alpha kC m
          let E := literalCutoffDepthEvent hP nu C1 alpha m y
          let Q := openCube y (3 ^ m)
          let Q' := openCube y (3 ^ (m - 1))
          let s := (effectiveDiffusivity P hP m nu : ℝ)
          MeasurableSet E ∧ P.toMeasure E = 1 ∧ Measurable (X y) ∧
            (∀ v j, X (y + v) j = X y (ShellField.translateSequence v j)) ∧
            (∀ N : ℕ, P.toMeasure {j | N ≤ X y j} ≤
              ENNReal.ofReal (Creg * Real.exp
                (-((1 - alpha) ^ 2 * ((N : ℝ) - Creg)) / (Creg * gamma)))) ∧
            ∀ᵐ j ∂P.toMeasure, j ∈ E ∧ ∃ hj : j ∈ OmegaReg d gamma,
              ∀ sign : Bool, ∀ L : Option ℤ, (∀ l ∈ L, m ≤ l) →
                let b := fun (l : ℤ) x => (if sign then (1 : ℝ) else -1) •
                  Cutoff.cutoff l (Gauge.cutoffSampleOfOmegaReg hg.1 ⟨j, hj⟩) x
                let bInf := fun x => (if sign then (1 : ℝ) else -1) • anchoredStream hg ⟨j, hj⟩ x
                ∀ (g : Vec d → Vec d), holdercutDataSeminorm Q g < ∞ →
                  ∀ u : H1Function Q,
                    IsDivFormWeakSolutionOn (fun x => (nu : ℝ) • (1 : Mat d) + (L.elim bInf b) x)
                      Q u g →
                    ∀ V : Set (Vec d), (V = Q' ∨ (V = closure Q ∧
                      ∃ w : H10Function Q, u = w.toH1Function)) →
                      (∃ v : Vec d → ℝ, v =ᵐ[volume.restrict (V ∩ Q)] u.toFun ∧
                        ContinuousOn v V ∧
                        (V = closure Q → ∀ x ∈ closure Q \ Q, v x = 0) ∧
                        ∀ x ∈ V, ∀ z ∈ V,
                          (3 : ℝ) ^ (alpha * (m : ℝ)) * |v x - v z| ≤
                            Creg * (3 : ℝ) ^ ((1 - alpha) * (X y j : ℝ) / 2) *
                              holdercutEstimateDatum m y s u.toFun g * euclideanDist x z ^ alpha) ∧
                      ∀ x ∈ V ∩ Q, ∀ n : ℤ, n ≤ m - (X y j : ℤ) →
                        let f := fun w => Real.sqrt (vecNormSq (u.grad w))
                        Real.sqrt nu * normalizedL2On (truncatedOpenCube y x (3 ^ m) (3 ^ n)) f ≤
                          Creg * (3 : ℝ) ^ ((1 - alpha) * ((m : ℝ) - n)) *
                            (Real.sqrt nu * normalizedL2On Q f +
                              (Real.sqrt s)⁻¹ * (3 : ℝ) ^ ((m : ℝ) / 2) *
                                (holdercutDataSeminorm Q g).toReal)

/-- Admissible active blocks. -/
@[expose] def IsActiveEnergyBlock (gamma cstar : ℝ) (ν : {v : ℝ // 0 < v})
    (cH : ℝ) (m : ℤ) (c1 : ℝ) (h0 : ℤ) : Prop :=
  (∃ (hg : 0 < gamma) (hc : 0 < cstar),
    ABKHomogenization.activeScale
      ⟨Real.sqrt (cstar / gamma), Real.sqrt_pos.2 (div_pos hc hg)⟩ ⟨gamma, hg⟩ ν ≤ m) ∧
  0 < c1 ∧ c1 ≤ cH ∧ 4 ≤ Blocks.blockWidth c1 gamma ∧
  1 ≤ h0 ∧ 4 * h0 ≤ Blocks.blockWidth c1 gamma

/-- The neutral, restored and sign-reversed block skews, in order.
These are the retained sums characterized in
`Blocks.neutralBlockCoefficient_eq_retained` and
`Blocks.negativeBlockCoefficient_eq_retained`. -/
noncomputable abbrev blockSkewChoices (d : ℕ) (m h h0 : ℤ) :
    Set (ShellSequence d → Vec d → Mat d) :=
  {fun ω x => Blocks.retainedShellSum (m + h) (Finset.Ioc m (m + h0)) ∅ ω x,
   fun ω x => Blocks.retainedShellSum (m + h) ∅ ∅ ω x,
   fun ω x => Blocks.retainedShellSum (m + h) ∅ (Finset.Ioc m (m + h0)) ω x}

/-- Normalized energy of a gradient. -/
noncomputable abbrev blockNormalizedEnergy {d : ℕ} (ν σ : ℝ) (Q : Set (Vec d))
    (grad : Vec d → Vec d) : ℝ :=
  Real.sqrt (ν / σ) * normalizedL2On Q (fun x => ‖HilbertVec.ofVec (grad x)‖)

/-- Realization of a stationary gradient with its affine slope. -/
noncomputable abbrev blockGradientRealization {d : ℕ}
    {P : ProbabilityMeasure (ShellSequence d)} (e : Vec d)
    (F : Lp (HilbertVec d) 2 P.toMeasure) (ω : ShellSequence d) (x : Vec d) : Vec d :=
  e + (Grad.shellRealization F ω x).toVec

/-- The witness property for the two constants of the block energy
proposition, used to define the blocks of the contraction step. Its
existential closure is `Energy.blockEnergyStmt`. -/
@[expose] def isOmissionBlockEnergyConstants (d : ℕ) (cstar cH K1 : ℝ) : Prop :=
  0 < cH ∧ cH ≤ 1 ∧ 0 < K1 ∧
  ∃ gamma0 : ℝ, 0 < gamma0 ∧ gamma0 ≤ 1 / 32 ∧
    ∀ gamma : ℝ, 0 < gamma → gamma ≤ gamma0 →
      ∀ (P : ProbabilityMeasure (ShellSequence d)) (hP : ShellLaw d gamma cstar P)
        (ν : {v : ℝ // 0 < v}) (m : ℤ) (c1 : ℝ) (h0 : ℤ),
      IsActiveEnergyBlock gamma cstar ν cH m c1 h0 →
      let h := Blocks.blockWidth c1 gamma
      let σ : ℝ := effectiveDiffusivity P hP m ν
      ∀ κ ∈ blockSkewChoices d m h h0, ∀ e : Vec d, ‖HilbertVec.ofVec e‖ = 1 →
      ∀ (z : Vec d) (r : ℝ), (m : ℝ) ≤ r → r ≤ ((m + h : ℤ) : ℝ) →
      ∀ F Fstar : Lp (HilbertVec d) 2 P.toMeasure,
        Grad.IsShellStationaryGradient P (fun ω => (ν : ℝ) • (1 : Mat d) + κ ω 0) e F →
        Grad.IsShellStationaryGradient P
          (fun ω => ((ν : ℝ) • (1 : Mat d) + κ ω 0).transpose) e Fstar →
        let Q := openCube z ((3 : ℝ) ^ r)
        let D := fun ω => blockNormalizedEnergy ν σ Q (blockGradientRealization e F ω)
        let Dstar := fun ω => blockNormalizedEnergy ν σ Q (blockGradientRealization e Fstar ω)
        MemLp D 64 P.toMeasure ∧ MemLp Dstar 64 P.toMeasure ∧
          eLpNorm D 64 P.toMeasure + eLpNorm Dstar 64 P.toMeasure ≤ ENNReal.ofReal K1

/-- The signed version of the resolvent pairing sum.
The two terms are expectations of absolute values. -/
@[expose] def signedResolventPairingBound {d : ℕ} [NeZero d] {gamma : ℝ}
    (hgamma : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32)
    (P : ProbabilityMeasure (ShellSequence d)) (adjoint : Bool) (M : ℕ+)
    (lam : Set.Ioi (0 : ℝ)) (kappa C : ℝ) : Prop :=
  let r := (3 : ℝ) ^ (M : ℕ)
  let Q := openCube (0 : Vec d) r
  ∀ (f g : KilledBoundedLoad Q) (mu nu : Set.Ioi (0 : ℝ)),
    (mu : ℝ) ≤ nu → (nu : ℝ) ≤ 1 →
      let R := fun (j : ShellSequence d) (v : Set.Ioi (0 : ℝ)) (h : KilledBoundedLoad Q) =>
        killedResolventOnSamples hgamma j (0 : Vec d) r v.property lam.property.le h.1
      let F := fun j =>
        let j' := if adjoint then ShellField.negateSequence j else j
        let u := gradient (R j' nu f)
        let v := gradient (R (ShellField.negateSequence j') nu g)
        |(nu : ℝ) * inner ℝ v u|
      let G := fun j =>
        let j' := if adjoint then ShellField.negateSequence j else j
        |inner ℝ g.1 (toL2 (R j' mu f) - toL2 (R j' nu f))|
      AEMeasurable F P.toMeasure ∧ AEMeasurable G P.toMeasure ∧
      (∫⁻ j, ENNReal.ofReal (F j) ∂P.toMeasure) +
          (∫⁻ j, ENNReal.ofReal (G j) ∂P.toMeasure) ≤
        ENNReal.ofReal (C * (nu : ℝ) ^ kappa *
          (eLpNorm f.1 ∞ (volume.restrict Q)).toReal *
          (eLpNorm g.1 ∞ (volume.restrict Q)).toReal)

/-- The property required of the resolvent rate exponent `κ`. -/
@[expose] def isResolventRateExponent (d : ℕ) [NeZero d] (cstar kappa : ℝ) : Prop :=
  0 < kappa ∧
  ∃ gamma0 : ℝ, 0 < gamma0 ∧
    ∃ hcap : gamma0 ≤ 1 / 32,
    ∀ (gamma : ℝ) (hg : 0 < gamma) (hsmall : gamma ≤ gamma0)
      (M : ℕ+) (lam : Set.Ioi (0 : ℝ)),
      ∃ C : ℝ, 0 < C ∧
        ∀ (P : ProbabilityMeasure (ShellSequence d)), ShellLaw d gamma cstar P →
          signedResolventPairingBound ⟨hg, hsmall.trans hcap⟩ P false M lam kappa C

end SpontaneousStochasticity.Interfaces.Common
