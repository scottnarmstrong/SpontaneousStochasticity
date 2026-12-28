module

public import SpontaneousStochasticity.Interfaces.Fixed
public import SpontaneousStochasticity.Interfaces.Blocksetup
public import SpontaneousStochasticity.Affine.Setup
public import SpontaneousStochasticity.Diffstat.Viscosity
public import SpontaneousStochasticity.Grad.AdjointField
public import SpontaneousStochasticity.Pairing.RandomScore

/-! # Mean pairing and uniform local norms for affine-trace Dirichlet potentials -/

public section

namespace SpontaneousStochasticity.Interfaces.Dirmean

open Algsuperdiff.Section4.Support Homogenization MeasureTheory
open scoped ENNReal InnerProductSpace

/-- Admissible cell sizes. -/
noncomputable abbrev dirichletCellMinScale (d : ℕ) : ℤ :=
  ⌈Real.log (Real.sqrt (d : ℝ)) / Real.log 3⌉ + 2

/-- The nonnegative smooth partition bump.
The lattice translates use the spacing of the cell partition. -/
@[expose] def isDirichletCellBump {d : ℕ} (j : ℤ) (C : ℝ) (ψ : Vec d → ℝ) : Prop :=
  ContDiff ℝ (⊤ : ℕ∞) ψ ∧
  HasCompactSupport ψ ∧
  tsupport ψ ⊆ openCube 0 ((2 / 3) * (3 : ℝ) ^ j) ∧
  (∀ x, 0 ≤ ψ x) ∧
  (∀ x : Vec d, (∑' l : Fin d → ℤ,
    ψ (x - ((3 : ℝ) ^ (j - 1)) • (fun i => (l i : ℝ)))) = 1) ∧
  (⨆ x : Vec d, ENNReal.ofReal |ψ x|) +
    ENNReal.ofReal ((3 : ℝ) ^ j) * (⨆ x : Vec d, ENNReal.ofReal
      ‖HilbertVec.ofVec (fun i => fderiv ℝ ψ x (basisVec i))‖) ≤ ENNReal.ofReal C

/-- The affine-trace harmonic potential, written on H¹ representatives. Its underlying class
is `Affine.affineDirichletValue` by `Affine.affine_dirichlet_value_has_lift`
and uniqueness of the weak Dirichlet problem. -/
@[expose] def isDirichletCellPotential {d : ℕ} (Q : Set (Vec d))
    (A : CoeffField d) (e : Vec d) (w : H1Function Q) : Prop :=
  (∃ h : H1Function Q, (∀ x, h.toFun x = vecDot e x) ∧ (∀ x, h.grad x = e) ∧
    HasZeroTraceDifferenceOn Q w h) ∧ IsDivFormWeakSolutionOn A Q w 0

/-- The unique affine-trace Dirichlet potential as an equivalence class. -/
@[expose] def dirichletCellPotentialExistsUniqueStmt : Prop :=
  ∀ (d : ℕ) [NeZero d] (n : ℤ) (ν upper : ℝ), 0 < ν →
    let Q := openCube (0 : Vec d) ((3 : ℝ) ^ n)
    ∀ A : CoeffField d, IsEllipticFieldOn ν upper Q A →
    ∀ e : Vec d, ‖HilbertVec.ofVec e‖ = 1 →
    ∃! v : ScalarL2 Q, ∃ w : H1Function Q,
      w.toScalarL2 = v ∧ isDirichletCellPotential Q A e w

/-- The cell bump has the specified average, and the affine-trace potential is unique as an
H¹ class. -/
@[expose] def dirichletMatrixMeanPotentialsStmt : Prop :=
  (∀ d : ℕ, 2 ≤ d → ∃ C : ℝ, 0 < C ∧
    ∀ m k : ℤ, dirichletCellMinScale d ≤ k →
      (∃ ψ : Vec d → ℝ, isDirichletCellBump (m + k) C ψ) ∧
      ∀ ψ : Vec d → ℝ, isDirichletCellBump (m + k) C ψ →
        volumeAverage (openCube (0 : Vec d) ((3 : ℝ) ^ (m + k))) ψ = (3 : ℝ) ^ (-(d : ℤ))) ∧
  dirichletCellPotentialExistsUniqueStmt

/-- The least fixed-cutoff depth, including infinity, is unique. -/
@[expose] def dirichletFixedCutoffDepthExistsUniqueStmt : Prop :=
  ∀ (d : ℕ) [NeZero d] (m : ℤ) (αFC δFC : ℝ) (σ : Set.Ioi (0 : ℝ)),
    0 < αFC → 0 < δFC →
    ∀ (a : ShellSequence d → Homogenization.Book.Ch02.TriadicCoeffFamily d)
      (z : Vec d) (ω : ShellSequence d),
      ∃! X, Fixed.isFixedCutoffDepth a σ m αFC δFC z ω X

/-- The mean estimate with the source constants supplied explicitly.
The stationary pairing in `Diffstat.effectiveDiffusivity_hasDerivAt_energy`
is the viscosity derivative of the effective diffusivity. -/
@[expose] def dirichletMatrixMeanBound (d : ℕ) (cstar Creg αFC Cψ C4 gamma0 : ℝ) : Prop :=
  ∀ gamma : ℝ, 0 < gamma → gamma ≤ gamma0 →
    ∀ (P : ProbabilityMeasure (ShellSequence d)) (hP : ShellLaw d gamma cstar P)
      (ν : {v : ℝ // 0 < v}) (m k : ℤ), dirichletCellMinScale d ≤ k →
    let n := m + k + 2
    let Q := openCube (0 : Vec d) ((3 : ℝ) ^ n)
    let U := openCube (0 : Vec d) ((3 : ℝ) ^ (m + k))
    let σ : ℝ := effectiveDiffusivity P hP m ν
    let κ := fun ω => Blocks.retainedShellSum m ∅ ∅ ω
    let A := fun ω x => (ν : ℝ) • (1 : Mat d) + κ ω x
    ∀ ψ : Vec d → ℝ, isDirichletCellBump (m + k) Cψ ψ →
    ∀ i j : Fin d,
    let e := basisVec i
    let e' := basisVec j
    ∀ w wstar : ShellSequence d → H1Function Q,
      (∀ᵐ ω ∂P.toMeasure, isDirichletCellPotential Q (A ω) e (w ω) ∧
        isDirichletCellPotential Q (fun x => (A ω x).transpose) e' (wstar ω)) →
      let f := fun ω => (ν : ℝ) * volumeAverage U
        (fun x => ψ x * vecDot ((w ω).grad x) ((wstar ω).grad x))
      let hk := Blocks.retainedShellSum_cutoff_isStationarySkewField hP m
      let F := Diffstat.stationaryCorrection hP hk ν e
      let H := Diffstat.stationaryCorrection hP (Grad.stationarySkewField_neg hk) ν e
      let σderiv := ∫ ω, ⟪HilbertVec.ofVec e + F ω, HilbertVec.ofVec e + H ω⟫_ℝ ∂P.toMeasure
      Integrable f P.toMeasure ∧
      ENNReal.ofReal |(∫ ω, f ω ∂P.toMeasure) -
        (3 : ℝ) ^ (-(d : ℤ)) * vecDot e e' * (ν : ℝ) * σderiv| ≤
        ENNReal.ofReal (C4 * (3 : ℝ) ^ (-αFC * (k : ℝ)) * σ) *
          Pairing.localPairingFourthMoment hP Creg m ν

/-- The mean matrix pairing differs from the viscosity derivative by the
cutoff-scale error. -/
@[expose] def dirichletMatrixMeanStmt : Prop :=
  ∀ (d : ℕ) (cstar Cψ : ℝ) (hd : 2 ≤ d), 0 < cstar → 0 < Cψ →
    letI : NeZero d := ⟨Nat.ne_of_gt (lt_of_lt_of_le Nat.zero_lt_two hd)⟩
    ∀ Creg : ℝ, Common.isCutoffPairingRegularityConstant d cstar Creg →
    ∃ αFC C4 gamma0 : ℝ,
      0 < αFC ∧ αFC ≤ 1 / 4 ∧ 0 < C4 ∧ 0 < gamma0 ∧ gamma0 ≤ 1 / 32 ∧
      Creg * Real.sqrt gamma0 ≤ 1 / 4 ∧
      dirichletMatrixMeanBound d cstar Creg αFC Cψ C4 gamma0

end SpontaneousStochasticity.Interfaces.Dirmean
