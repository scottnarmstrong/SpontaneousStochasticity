module

public import SpontaneousStochasticity.Interfaces.Energy
public import SpontaneousStochasticity.EuclideanProjection.Extension
public import SpontaneousStochasticity.CoarseObservables.Model
public import SpontaneousStochasticity.Blocks.Fields
public import SpontaneousStochasticity.Blocks.FieldClass
public import SpontaneousStochasticity.EuclideanProjection.Exhaustion
public import SpontaneousStochasticity.Grad.PotentialSpace
public import SpontaneousStochasticity.Statements.Defs.TriadicCube
public import SpontaneousStochasticity.Shell.Restrictions
public import SpontaneousStochasticity.Grad.StationaryFluxResponse
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import SpontaneousStochasticity.Affine.Coordinates
public import SpontaneousStochasticity.Blocks.FieldSymmetry
public import SpontaneousStochasticity.CoarseObservables.Multiscale
public import SpontaneousStochasticity.Grad.SkewCoefficientLaw
public import SpontaneousStochasticity.Pairing.Basic
public import Homogenization.Sobolev.Fractional.EuclideanWsp
public import Algsuperdiff.Section3.Provider.Corrector.SolenoidalStream

/-! # Blocks and cutoff-scale estimates for the contraction -/

public section

namespace SpontaneousStochasticity.Interfaces.Blocksetup

open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3.Cutoff Algsuperdiff.Section4.Support
open Homogenization MeasureTheory
open scoped ENNReal Matrix.Norms.Elementwise

/-- Block budget constant. -/
noncomputable abbrev contractionBlockK (K1 Creg cH : ℝ) : ℝ :=
  max K1 (max Creg cH⁻¹)

/-- Smallness bounds used throughout the contraction argument. -/
@[expose] def IsContractionRegime (gamma Creg : ℝ) : Prop :=
  0 < gamma ∧ 1 ≤ Creg ∧ Creg * Real.sqrt gamma + gamma ≤ 1 / 4 ∧
    8 * gamma ≤ 1 / 128

/-- The three block coefficients with the omitted-shell increment separated. -/
@[expose] def sensitivityBlockBlockStmt : Prop :=
  ∀ (d : ℕ) (cstar : ℝ) (hd : 2 ≤ d), 0 < cstar →
    letI : NeZero d := ⟨Nat.ne_of_gt (lt_of_lt_of_le Nat.zero_lt_two hd)⟩
    ∀ Creg : ℝ, Common.isCutoffPairingRegularityConstant d cstar Creg →
    ∀ K1 cH : ℝ, Common.isOmissionBlockEnergyConstants d cstar cH K1 →
    ∀ gamma : ℝ, IsContractionRegime gamma Creg →
    ∀ (P : ProbabilityMeasure (ShellSequence d)) (hP : ShellLaw d gamma cstar P)
      (ν : {v : ℝ // 0 < v}) (m : ℤ) (c1 : ℝ) (h0 : ℤ),
    let K := contractionBlockK K1 Creg cH
    Energy.IsActiveEnergyBlock gamma cstar ν K⁻¹ m c1 h0 →
    let h := Blocks.blockWidth c1 gamma
    let B := Blocks.normalizedUpperBlock P hP ν m h h0
    let klow := fun ω => finiteShellIncrement ω m (m + h0)
    let σ : ℝ := effectiveDiffusivity P hP m ν
    ∀ (hg : 0 < gamma) (ω : OmegaReg d gamma) (x : Vec d),
      let a := coefficientCutoff ν.1 m (Gauge.cutoffSampleOfOmegaReg hg ω) x
      let a0 := Blocks.neutralBlockCoefficient hg ν.1 m h h0 ω x
      let aplus := Blocks.positiveBlockCoefficient hg ν.1 m h h0 ω x
      let aminus := Blocks.negativeBlockCoefficient hg ν.1 m h h0 ω x
      K = max K1 (max Creg (1 / cH)) ∧ h = ⌊c1 * (Real.sqrt gamma)⁻¹⌋ ∧
      B ω.1 x = σ⁻¹ • finiteShellIncrement ω.1 (m + h0) (m + h) x ∧
      a0 = a + σ • B ω.1 x ∧ aplus = a0 + klow ω.1 x ∧ aminus = a0 - klow ω.1 x ∧
      aplus = coefficientCutoff ν.1 (m + h) (Gauge.cutoffSampleOfOmegaReg hg ω) x

/-- The column divergence.
The ABK divergence acts on rows, so supply the transposed entries. -/
noncomputable abbrev blockColumnDivergence {d : ℕ} (H : Vec d → Mat d) : Vec d → Vec d :=
  Algsuperdiff.Section3.Provider.Corrector.streamDivergence (fun i j x => H x j i)

/-- The normalized size of first and second derivatives, for fields with continuous second
derivatives. -/
@[expose] noncomputable def forcingHolderGauge {d : ℕ} (m : ℤ) (σ : ℝ) (U : Set (Vec d))
    (H : Vec d → Mat d) : ℝ≥0∞ :=
  ENNReal.ofReal σ⁻¹ *
    (ENNReal.ofReal ((3 : ℝ) ^ m) * eLpNorm
      (fun x => ShellField.matrixDerivativeNorm (fderiv ℝ H x)) ∞ (volume.restrict U) +
     ENNReal.ofReal ((3 : ℝ) ^ (2 * m)) * eLpNorm
      (fun x => ShellField.matrixSecondDerivativeNorm (fderiv ℝ (fderiv ℝ H) x))
      ∞ (volume.restrict U))

/-- The formula for the normalized derivative gauge on a cube at scale j. -/
@[expose] def forcingHolderGaugeStmt : Prop :=
  ∀ (d : ℕ) (m j : ℤ), m ≤ j → j ≤ m + 3 →
    ∀ (z : Vec d) (σ : ℝ), 0 < σ →
    let U := openCube z ((3 : ℝ) ^ j)
    ∀ H : Vec d → Mat d, ContDiffOn ℝ 2 H U →
      (∀ x ∈ U, (H x).transpose = -H x) →
      forcingHolderGauge m σ U H =
        ENNReal.ofReal σ⁻¹ *
          (ENNReal.ofReal ((3 : ℝ) ^ m) *
            eLpNorm (fun x => ShellField.matrixDerivativeNorm (fderiv ℝ H x)) ∞
              (volume.restrict U) +
           ENNReal.ofReal ((3 : ℝ) ^ (2 * m)) *
            eLpNorm (fun x => ShellField.matrixSecondDerivativeNorm (fderiv ℝ (fderiv ℝ H) x))
              ∞ (volume.restrict U))

/-- The ABK fractional seminorm of order 3/8 in the coordinates of a translated cube. -/
noncomputable abbrev blockFractionalSeminorm {d : ℕ} (z : Vec d) (j : ℤ)
    (f : Vec d → Vec d) : ℝ≥0∞ :=
  cubeEuclideanWspESeminorm (originCube d j) ⟨3 / 8, by norm_num, by norm_num⟩
    FiniteLpExponent.two (fun x => f (x + z))

/-- The product load is controlled in both Hölder and fractional seminorms. -/
@[expose] def forcingHolderStmt : Prop :=
  ∀ d : ℕ, ∃ C : ℝ, 0 < C ∧
    ∀ (m j : ℤ), m ≤ j → j ≤ m + 3 →
    ∀ (z : Vec d) (σ β : ℝ), 0 < σ → 0 ≤ β → β ≤ 1 / 4 →
    let U := openCube z ((3 : ℝ) ^ j)
    ∀ H : Vec d → Mat d, ContDiffOn ℝ 2 H U →
    (∀ x ∈ U, (H x).transpose = -H x) →
    ∀ w : Vec d → ℝ, Pairing.pairingHolderSeminormOn U (1 - β) w < ⊤ →
    let F := fun x => (w x - volumeAverage U w) • blockColumnDivergence H x
    ENNReal.ofReal σ⁻¹ *
        (ENNReal.ofReal ((3 : ℝ) ^ ((1 - β) * (m : ℝ))) *
            Pairing.pairingHolderSeminormOn U (1 - β) (HilbertVec.ofVec ∘ F) +
          ENNReal.ofReal ((3 : ℝ) ^ ((3 / 8 : ℝ) * (j : ℝ))) * blockFractionalSeminorm z j F) ≤
      ENNReal.ofReal C * forcingHolderGauge m σ U H *
        ENNReal.ofReal ((3 : ℝ) ^ (-β * (m : ℝ))) * Pairing.pairingHolderSeminormOn U (1 - β) w

/-- Derivative and value moments for any band of shells in a block. -/
@[expose] def contractionShellsStmt : Prop :=
  ∀ (d : ℕ) (cstar : ℝ) (hd : 2 ≤ d), 0 < cstar →
    letI : NeZero d := ⟨Nat.ne_of_gt (lt_of_lt_of_le Nat.zero_lt_two hd)⟩
    ∀ Creg : ℝ, Common.isCutoffPairingRegularityConstant d cstar Creg →
    ∀ K1 cH : ℝ, Common.isOmissionBlockEnergyConstants d cstar cH K1 →
    ∃ gamma0 : ℝ, 0 < gamma0 ∧ gamma0 ≤ 1 / 32 ∧
      Creg * Real.sqrt gamma0 + gamma0 ≤ 1 / 4 ∧ 8 * gamma0 ≤ 1 / 128 ∧
    ∀ p : ℝ, 1 ≤ p → ∃ C : ℝ, 0 < C ∧
    ∀ (gamma c1 : ℝ), gamma ≤ gamma0 → IsContractionRegime gamma Creg →
    ∀ (P : ProbabilityMeasure (ShellSequence d)) (hP : ShellLaw d gamma cstar P)
      (ν : {v : ℝ // 0 < v}) (m h0 : ℤ),
    Energy.IsActiveEnergyBlock gamma cstar ν (contractionBlockK K1 Creg cH)⁻¹ m c1 h0 →
    let h := Blocks.blockWidth c1 gamma
    ∀ a b : ℤ, 0 ≤ a → a < b → b ≤ h → (h : ℝ) ≤ gamma⁻¹ →
    ∀ (z : Vec d) (j : ℤ), m ≤ j → j ≤ m + 3 →
    let U := openCube z ((3 : ℝ) ^ j)
    let σ : ℝ := effectiveDiffusivity P hP m ν
    let k := fun ω => finiteShellIncrement ω (m + a) (m + b)
    let H := fun ω => forcingHolderGauge m σ U (k ω)
    let S := fun ω => Blocks.skewSupNorm U (k ω)
    AEMeasurable H P.toMeasure ∧
    (∫⁻ ω, (H ω) ^ p ∂P.toMeasure) ^ p⁻¹ ≤
      ENNReal.ofReal (C * Real.sqrt gamma * (3 : ℝ) ^ (-a)) ∧
    MemLp S (ENNReal.ofReal p) P.toMeasure ∧
    ENNReal.ofReal σ⁻¹ * eLpNorm S (ENNReal.ofReal p) P.toMeasure ≤
      ENNReal.ofReal (C * Real.sqrt (gamma * ((b - a : ℤ) : ℝ)))

/-- The Chapter 2 coefficient family in the coordinates of a translated cube. -/
noncomputable abbrev blockCenteredCoeffFamily {d : ℕ} (ν : {v : ℝ // 0 < v})
    (z : Vec d) (k : C(Vec d, Mat d)) (hskew : ∀ x, (k x).transpose = -k x)
    (adjoint : Bool) : Homogenization.Book.Ch02.TriadicCoeffFamily d :=
  let k₀ : C(Vec d, Mat d) :=
    if adjoint then
      ⟨fun x => (k (x + z)).transpose, (k.continuous.comp (continuous_id.add continuous_const)).matrix_transpose⟩
    else
      k.comp ⟨fun x => x + z, continuous_id.add continuous_const⟩
  let hk₀ : ∀ x, (k₀ x).transpose = -k₀ x := by
    intro x
    cases adjoint with
    | false => exact hskew (x + z)
    | true =>
      change (k (x + z)).transpose.transpose = -(k (x + z)).transpose
      rw [Matrix.transpose_transpose, hskew, neg_neg]
  Homogenization.Book.Ch04.triadicCoeffFamilyOfAELocallyUniformlyEllipticField
    (Grad.skewRegCoeff ν k₀) (Grad.skewRegCoeff_locallyUniformlyElliptic ν ν.2 k₀ hk₀)

/-- Uniform inverse ellipticity moments in the three allowed field and scale ranges. -/
@[expose] def blockHolderEllipticityStmt : Prop :=
  ∀ (d : ℕ) (cstar : ℝ) (hd : 2 ≤ d), 0 < cstar →
    letI : NeZero d := ⟨Nat.ne_of_gt (lt_of_lt_of_le Nat.zero_lt_two hd)⟩
    ∀ Creg : ℝ, Common.isCutoffPairingRegularityConstant d cstar Creg →
    ∀ K1 cH : ℝ, Common.isOmissionBlockEnergyConstants d cstar cH K1 →
    ∃ gamma0 : ℝ, 0 < gamma0 ∧ gamma0 ≤ 1 / 32 ∧
      Creg * Real.sqrt gamma0 + gamma0 ≤ 1 / 4 ∧ 8 * gamma0 ≤ 1 / 128 ∧
    ∀ p : ℝ, 1 ≤ p → ∃ C : ℝ, 0 < C ∧
    ∀ gamma : ℝ, gamma ≤ gamma0 → IsContractionRegime gamma Creg →
    ∀ (P : ProbabilityMeasure (ShellSequence d)) (hP : ShellLaw d gamma cstar P)
      (ν : {v : ℝ // 0 < v}) (m : ℤ) (c1 : ℝ) (h0 : ℤ),
      Energy.IsActiveEnergyBlock gamma cstar ν (contractionBlockK K1 Creg cH)⁻¹ m c1 h0 →
    let h := Blocks.blockWidth c1 gamma
    let σ : ℝ := effectiveDiffusivity P hP m ν
    ∀ (z : Vec d) (ℓ : ℤ), m ≤ ℓ →
    ∀ (b : ℤ) (omitted flip : Finset ℤ),
      ((b = m ∧ omitted = ∅ ∧ flip = ∅) ∨
       (b = m + h ∧ ℓ ≤ m + 3 ∧
         ((omitted = Finset.Ioc m (m + h0) ∧ flip = ∅) ∨
          (omitted = ∅ ∧ flip = ∅) ∨ (omitted = ∅ ∧ flip = Finset.Ioc m (m + h0)))) ∨
       (b = m + h ∧ ℓ ≤ m + h0 + 1 ∧ omitted = Finset.Ioc m (m + h0) ∧ flip = ∅)) →
    ∀ adjoint : Bool,
      let L := fun ω =>
        let a := blockCenteredCoeffFamily ν z (Blocks.retainedShellSum b omitted flip ω)
          (Blocks.retainedShellSum_skew b omitted flip ω) adjoint
        σ * (Homogenization.Book.Ch02.lambdaSq (originCube d ℓ) (1 / 4) (.finite 2) a)⁻¹
      MemLp L (ENNReal.ofReal p) P.toMeasure ∧
      eLpNorm L (ENNReal.ofReal p) P.toMeasure ≤ ENNReal.ofReal C

/-- Coarse-grained Poincaré and the mean-gradient bound with the same right
side. -/
@[expose] def cgPoincareStmt : Prop :=
  ∀ d : ℕ, ∃ C : ℝ, 0 < C ∧
    ∀ (ℓ : ℤ) (z : Vec d) (ν σ lam upper : ℝ), 0 < ν → 0 < σ →
      ∀ (hlam : 0 < lam) (hupper : lam ≤ upper),
      let Q := openCube z ((3 : ℝ) ^ ℓ)
      ∀ (A : CoeffField d) (ha : IsEllipticFieldOn lam upper Q A),
      (∀ x ∈ Q, symmPart (A x) = ν • (1 : Mat d)) →
      ∀ f : H1Function Q, IsDivFormWeakSolutionOn A Q f 0 →
      let a := Affine.centeredAffineCoeffFamily hlam hupper ha
      let L := σ * (Homogenization.Book.Ch02.lambdaSq (originCube d ℓ) (1 / 4) (.finite 2) a)⁻¹
      let D := Energy.blockNormalizedEnergy ν σ Q f.grad
      let bound := C * Real.sqrt L * D
      (3 : ℝ) ^ (-ℓ) * normalizedL2On Q (fun x => f.toFun x - volumeAverage Q f.toFun) ≤ bound ∧
      ‖HilbertVec.ofVec (volumeAverageVec Q f.grad)‖ ≤ bound

end SpontaneousStochasticity.Interfaces.Blocksetup
