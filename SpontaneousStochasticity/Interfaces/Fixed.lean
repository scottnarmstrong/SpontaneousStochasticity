module

public import SpontaneousStochasticity.Interfaces.Defect
public import SpontaneousStochasticity.Grad.AffineRealization
public import SpontaneousStochasticity.Grad.StationaryExistence
public import SpontaneousStochasticity.Grad.AdjointField
public import SpontaneousStochasticity.Blocks.Fields
public import SpontaneousStochasticity.Blocks.ClassMembership
public import Algsuperdiff.Section3.Cutoff.ShellIndependence
public import SpontaneousStochasticity.Classical.CampanatoAverages
public import Homogenization.PDE.DirichletRHS

/-! # Fixed-cutoff homogenization interfaces -/

public section

namespace SpontaneousStochasticity.Interfaces.Fixed

open Algsuperdiff.Frozen.Assumptions (ShellField)
open Algsuperdiff.Section3.Cutoff (shellIndexSigma)
open Algsuperdiff.Section4.Support
open Homogenization MeasureTheory
open Blocks CoarseObservables Grad
open scoped ENNReal

/-- The fields and shell σ-algebras, using the retained-shell versions of the three block
fields. -/
@[expose] def isFixedCutoffField {d : ℕ} (γ : ℝ) (m r : ℤ)
    (κ : ShellSequence d → Vec d → Mat d)
    (G : {m : MeasurableSpace (ShellSequence d) // m ≤ MeasurableSpace.pi}) : Prop :=
  ∃ adjoint : Bool,
    let sign := if adjoint then (-1 : ℝ) else 1
    (r = m ∧ G.1 = shellIndexSigma (Set.Iic m) ∧
        κ = fun ω x => sign • retainedShellSum m ∅ ∅ ω x) ∨
    ∃ c₁ : ℝ, 0 < c₁ ∧ c₁ ≤ 1 ∧
      let h := blockWidth c₁ γ
      4 ≤ h ∧ r = m + h ∧
      ∃ h₀ : ℤ, 1 ≤ h₀ ∧ 4 * h₀ ≤ h ∧
        let I := Finset.Ioc m (m + h₀)
        (G.1 = shellIndexSigma {k | k ≤ m ∨ m + h₀ < k ∧ k ≤ r} ∧
          κ = fun ω x => sign • retainedShellSum r I ∅ ω x) ∨
        (G.1 = shellIndexSigma (Set.Iic r) ∧
          (κ = (fun ω x => sign • retainedShellSum r ∅ ∅ ω x) ∨
           κ = (fun ω x => sign • retainedShellSum r ∅ I ω x)))

/-- The least depth satisfying the fixed-cutoff tests.
The extended natural `⊤` is eligible with no finite tests. -/
@[expose] def isFixedCutoffDepth {d : ℕ} [NeZero d]
    (a : ShellSequence d → Book.Ch02.TriadicCoeffFamily d) (s : {v : ℝ // 0 < v})
    (r : ℤ) (α δ : ℝ) (z : Vec d) (ω : ShellSequence d) (X : ℕ∞) : Prop :=
  IsLeast ({⊤} ∪ {k : ℕ∞ | ∃ l : ℕ, k = (l : ℕ∞) ∧
    ∀ j : ℤ, r + (l : ℤ) ≤ j →
      Defect.fixedCutoffDefect a s j z ω ≤ δ * (3 : ℝ) ^ (-α * ((j - r : ℤ) : ℝ))}) X

/-- The least extended depth is well defined for every field in the list. -/
@[expose] def fixedCutoffDepthStmt : Prop :=
  ∀ (d : ℕ) [NeZero d] (γ cstar : ℝ) (P : ProbabilityMeasure (ShellSequence d)),
    ShellLaw d γ cstar P →
    ∀ (ν : {v : ℝ // 0 < v}) (m r : ℤ) (κ : ShellSequence d → Vec d → Mat d)
      (G : {m : MeasurableSpace (ShellSequence d) // m ≤ MeasurableSpace.pi}), isFixedCutoffField γ m r κ G →
    ∀ (hκ : IsStationarySkewField P κ (Real.sqrt (d : ℝ) * (3 : ℝ) ^ r))
      (hs : 0 < shellEffectiveConductivity (shellSkewCoeffLaw P ν hκ))
      (α δ : ℝ), 0 < α → 0 < δ → ∀ (z : Vec d) (ω : ShellSequence d),
        ∃! X, isFixedCutoffDepth (SpontaneousStochasticity.Defect.finiteRangeCoeffFamily hκ ν)
          ⟨shellEffectiveConductivity (shellSkewCoeffLaw P ν hκ), hs⟩ r α δ z ω X

/-- The stationary corrector as a local weak potential. Its additive constant
cancels from the oscillation. -/
@[expose] def isFixedCutoffCorrector {d : ℕ} {P : ProbabilityMeasure (ShellSequence d)}
    (F : ShellGradientL2 P) (ω : ShellSequence d) (φ : Vec d → ℝ) : Prop :=
  ∀ M : ℕ+, let U := triadicCube d M
    let g := fun x => (shellRealization (F : ShellSequence d → HilbertVec d) ω x).toVec
    MemScalarL2 U φ ∧ GradMemL2On U g ∧ HasWeakGradientOn U φ g

/-- Existence of a weak potential for the stationary corrector, up to an additive
constant. -/
@[expose] def fixedCutoffCorrectorExistsStmt : Prop :=
  ∀ (d : ℕ) (γ cstar : ℝ) (P : ProbabilityMeasure (ShellSequence d)),
    ShellLaw d γ cstar P →
    ∀ (κ : ShellSequence d → Vec d → Mat d) (ν : {v : ℝ // 0 < v}) (m r : ℤ)
      (G : {m : MeasurableSpace (ShellSequence d) // m ≤ MeasurableSpace.pi}), isFixedCutoffField γ m r κ G →
    ∀ (e : Vec d) (F : ShellGradientL2 P),
      IsShellStationaryGradient P (fun ω => ν.1 • (1 : Mat d) + κ ω 0) e F →
        ∀ᵐ ω ∂P.toMeasure, ∃ φ, isFixedCutoffCorrector F ω φ

/-- The difference (u_{n,e}-\ell_e), represented by its L² class on the
cube. -/
@[expose] def isFixedCutoffDirichletCorrector {d : ℕ} (n : ℤ)
    (a : CoeffField d) (e : Vec d)
    (w : Lp ℝ 2 (volumeMeasureOn (openCube (0 : Vec d) ((3 : ℝ) ^ n)))) : Prop :=
  let U := openCube (0 : Vec d) ((3 : ℝ) ^ n)
  ∃ v : H10Function U,
    (w : Vec d → ℝ) =ᵐ[volumeMeasureOn U] v.toH1Function.toFun ∧
      IsZeroTraceDirichletRhsWeakSolution a U v (fun x => -matVecMul (a x) e)

/-- The affine Dirichlet corrector has a unique L² class in the standing
dimension range `2 ≤ d`. -/
@[expose] def fixedCutoffDirichletCorrectorExistsUniqueStmt : Prop :=
  ∀ (d : ℕ) [NeZero d], ∀ (_hd : 2 ≤ d) (γ : ℝ) (m r : ℤ) (κ : ShellSequence d → Vec d → Mat d)
    (G : {m : MeasurableSpace (ShellSequence d) // m ≤ MeasurableSpace.pi}), isFixedCutoffField γ m r κ G →
    ∀ (ν : {v : ℝ // 0 < v}) (e : Vec d) (n : ℤ) (ω : ShellSequence d),
      ∃! w, isFixedCutoffDirichletCorrector n (fun x => ν.1 • (1 : Mat d) + κ ω x) e w

/-- The normalized pair of corrector sizes `B_n`. -/
@[expose] noncomputable def fixedCutoffCorrectorSize {d : ℕ} (n : ℤ) (φ w : Vec d → ℝ) : ℝ :=
  let U := openCube (0 : Vec d) ((3 : ℝ) ^ n)
  (3 : ℝ) ^ (-n) *
    (SpontaneousStochasticity.Classical.normalizedCubeOscillation U φ + normalizedL2On U w)

/-- The integrated sum, using `G = e + F` and its adjoint counterpart. -/
@[expose] noncomputable def fixedCutoffEnergy {d : ℕ} {P : ProbabilityMeasure (ShellSequence d)}
    (F Ft : ShellGradientL2 P) (e z : Vec d) (n : ℤ) (ω : ShellSequence d) : ℝ :=
  volumeAverage (openCube z ((3 : ℝ) ^ n)) (fun x =>
    ‖HilbertVec.ofVec e + shellRealization (F : ShellSequence d → HilbertVec d) ω x‖ ^ 2 +
      ‖HilbertVec.ofVec e + shellRealization (Ft : ShellSequence d → HilbertVec d) ω x‖ ^ 2)

/-- The class, mean flux and energy identities at fixed parameters. -/
@[expose] def fixedCutoffMembershipAt {d : ℕ} (P : ProbabilityMeasure (ShellSequence d))
    (ν : {v : ℝ // 0 < v}) (κ : ShellSequence d → Vec d → Mat d) (r : ℤ)
    (G : {m : MeasurableSpace (ShellSequence d) // m ≤ MeasurableSpace.pi}) (A₁ c : ℝ) : Prop :=
  SpontaneousStochasticity.Defect.IsFixedCutoffClass P κ ν r A₁ 4 c ∧
    ∀ (hκ : IsStationarySkewField P κ (Real.sqrt (d : ℝ) * (3 : ℝ) ^ r))
      (e : Vec d), vecNormSq e = 1 →
      let a := fun ω => ν.1 • (1 : Mat d) + κ ω 0
      let s := shellEffectiveConductivity (shellSkewCoeffLaw P ν hκ)
      ∀ F : ShellGradientL2 P, IsShellStationaryGradient P a e F →
        F ∈ lpMeas (HilbertVec d) ℝ G.1 2 P.toMeasure ∧
        let g := fun ω => HilbertVec.ofVec e + F ω
        let j := fun ω => HilbertVec.ofVec (matVecMul (a ω) (g ω).toVec)
        Integrable j P.toMeasure ∧
        (∫ ω, j ω ∂P.toMeasure) = s • HilbertVec.ofVec e ∧
        ν.1 * (∫ ω, ‖g ω‖ ^ 2 ∂P.toMeasure) = s

/-- The pure-cutoff ellipticity clause, at a fixed uniform bound. -/
@[expose] def fixedCutoffEllipticityAt {d : ℕ} {γ cstar : ℝ}
    {P : ProbabilityMeasure (ShellSequence d)} (hP : ShellLaw d γ cstar P)
    (ν : {v : ℝ // 0 < v}) (r : ℤ) (C : ℝ) : Prop :=
  ∀ adjoint : Bool,
    let hκ := retainedShellSum_cutoff_isStationarySkewField hP r
    let S := effectiveDiffusivity P hP r ν
    let Y := fun ω => relativeCoarseEllipticity (originCube d (r + 1))
      (if adjoint then SpontaneousStochasticity.Defect.finiteRangeCoeffFamily (stationarySkewField_neg hκ) ν ω
        else SpontaneousStochasticity.Defect.finiteRangeCoeffFamily hκ ν ω) (1 / 4) S ^ 16
    Integrable Y P.toMeasure ∧ (∫ ω, Y ω ∂P.toMeasure) ≤ C

/-- The depth properties at fixed shared parameters. -/
@[expose] def fixedCutoffDepthPropertiesAt {d : ℕ} [NeZero d] {P : ProbabilityMeasure (ShellSequence d)}
    {κ : ShellSequence d → Vec d → Mat d} {r : ℤ}
    (hκ : IsStationarySkewField P κ (Real.sqrt (d : ℝ) * (3 : ℝ) ^ r))
    (ν : {v : ℝ // 0 < v}) (α δ c C : ℝ)
    (s : {v : ℝ // 0 < v}) (X : Vec d → ShellSequence d → ℕ∞) : Prop :=
  (∀ z ω, isFixedCutoffDepth (SpontaneousStochasticity.Defect.finiteRangeCoeffFamily hκ ν) s r α δ z ω (X z ω)) →
    (∀ z, Measurable (X z)) ∧
    (∀ z v ω, X (z + v) ω = X z (ShellField.translateSequence v ω)) ∧
    (∀ (Xt : Vec d → ShellSequence d → ℕ∞),
      (∀ z ω, isFixedCutoffDepth (SpontaneousStochasticity.Defect.finiteRangeCoeffFamily (stationarySkewField_neg hκ) ν)
        s r α δ z ω (Xt z ω)) → Xt = X) ∧
    ∀ z (k : ℕ), P.toMeasure.real {ω | (k : ℕ∞) < X z ω} ≤
      C * Real.exp (-c * (3 : ℝ) ^ (c * (k : ℝ)))

/-- The pointwise energy on the base cube.
Use the probability-one event of finite depth. -/
@[expose] def fixedCutoffBaseEnergyAt {d : ℕ} {P : ProbabilityMeasure (ShellSequence d)}
    (ν : {v : ℝ // 0 < v}) (F Ft : ShellGradientL2 P) (e z : Vec d) (r : ℤ)
    (s C : ℝ) (X : Vec d → ShellSequence d → ℕ∞) : Prop :=
  ∀ᵐ ω ∂P.toMeasure, X z ω < ⊤ ∧
    ν.1 * fixedCutoffEnergy F Ft e z r ω ≤ C * (3 : ℝ) ^ (d * (X z ω).toNat) * s

/-- The corrector moment clause at a fixed moment order and exponent. -/
@[expose] def fixedCutoffCorrectorDecayAt {d : ℕ} {P : ProbabilityMeasure (ShellSequence d)}
    (ν : {v : ℝ // 0 < v}) (κ : ShellSequence d → Vec d → Mat d) (r : ℤ)
    (α p Cp : ℝ) : Prop :=
  ∀ (e : Vec d), vecNormSq e = 1 → ∀ n : ℤ, r ≤ n →
    ∀ F : ShellGradientL2 P,
      IsShellStationaryGradient P (fun ω => ν.1 • (1 : Mat d) + κ ω 0) e F →
      ∀ (φ : ShellSequence d → Vec d → ℝ)
        (w : ShellSequence d → Lp ℝ 2 (volumeMeasureOn (openCube (0 : Vec d) ((3 : ℝ) ^ n)))),
        (∀ᵐ ω ∂P.toMeasure, isFixedCutoffCorrector F ω (φ ω) ∧
          isFixedCutoffDirichletCorrector n (fun x => ν.1 • (1 : Mat d) + κ ω x) e (w ω)) →
        eLpNorm (fun ω => fixedCutoffCorrectorSize n (φ ω) (w ω)) (ENNReal.ofReal p) P.toMeasure ≤
          ENNReal.ofReal (Cp * (3 : ℝ) ^ (-α * ((n - r : ℤ) : ℝ)))

/-- Membership and stationary mean identities, at a choice of the preceding defect
proposition's parameters. -/
@[expose] def fixedCutoffIStmt : Prop :=
  ∀ (d : ℕ) [NeZero d] (cstar : ℝ), 0 < cstar →
    ∃ (A₁ c α C γ₀ : ℝ) (Cp : ℝ → ℝ) (nδ : ℝ → ℤ),
      1 ≤ A₁ ∧ Defect.fcDefectAt d A₁ 4 c α C Cp nδ ∧ 0 < γ₀ ∧ γ₀ ≤ 1 / 32 ∧
      ∀ (γ : ℝ), 0 < γ → γ ≤ γ₀ →
      ∀ (P : ProbabilityMeasure (ShellSequence d)), ShellLaw d γ cstar P →
      ∀ (ν : {v : ℝ // 0 < v}) (m r : ℤ) (κ : ShellSequence d → Vec d → Mat d) G,
        isFixedCutoffField γ m r κ G → fixedCutoffMembershipAt P ν κ r G A₁ c

/-- Sixteenth ellipticity moment one scale above a pure cutoff. -/
@[expose] def fixedCutoffEllipticityStmt : Prop :=
  ∀ (d : ℕ) (cstar : ℝ), 0 < cstar →
    ∃ γ₀ C : ℝ, 0 < γ₀ ∧ γ₀ ≤ 1 / 32 ∧ 0 < C ∧
    ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
      ∀ (P : ProbabilityMeasure (ShellSequence d)) (hP : ShellLaw d γ cstar P)
        (ν : {v : ℝ // 0 < v}) (r : ℤ), fixedCutoffEllipticityAt hP ν r C

/-- The depth is measurable, covariant, invariant under transposition, and has a
stretched-exponential tail. -/
@[expose] def fixedCutoffIIIStmt : Prop :=
  ∀ (d : ℕ) [NeZero d] (cstar : ℝ), 0 < cstar →
    ∃ (A₁ cFC α CFC δ γ₀ c C : ℝ) (Cp : ℝ → ℝ) (nδ : ℝ → ℤ),
      1 ≤ A₁ ∧ Defect.fcDefectAt d A₁ 4 cFC α CFC Cp nδ ∧
      0 < δ ∧ 0 < γ₀ ∧ γ₀ ≤ 1 / 32 ∧ 0 < c ∧ 0 < C ∧
      ∀ (γ : ℝ), 0 < γ → γ ≤ γ₀ →
        ∀ (P : ProbabilityMeasure (ShellSequence d)), ShellLaw d γ cstar P →
        ∀ (ν : {v : ℝ // 0 < v}) (m r : ℤ) (κ : ShellSequence d → Vec d → Mat d) G,
          isFixedCutoffField γ m r κ G →
          ∀ (hκ : IsStationarySkewField P κ (Real.sqrt (d : ℝ) * (3 : ℝ) ^ r))
            (hs : 0 < shellEffectiveConductivity (shellSkewCoeffLaw P ν hκ)) X,
            fixedCutoffDepthPropertiesAt hκ ν α δ c C
              ⟨shellEffectiveConductivity (shellSkewCoeffLaw P ν hκ), hs⟩ X

/-- The normalized energy on every larger cube has all the stated moments. -/
@[expose] def fixedCutoffEnergyStmt : Prop :=
  ∀ (d : ℕ) (cstar : ℝ), 0 < cstar →
    ∃ γ₀ : ℝ, 0 < γ₀ ∧ γ₀ ≤ 1 / 32 ∧
      ∀ p : ℝ, 1 ≤ p → ∃ Cp : ℝ, 0 < Cp ∧
      ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
      ∀ (P : ProbabilityMeasure (ShellSequence d)) (hP : ShellLaw d γ cstar P)
        (ν : {v : ℝ // 0 < v}) (m r : ℤ) (κ : ShellSequence d → Vec d → Mat d) G,
        isFixedCutoffField γ m r κ G →
        ∀ (e z : Vec d), vecNormSq e = 1 → ∀ (n : ℤ), r ≤ n →
        let a := fun ω => ν.1 • (1 : Mat d) + κ ω 0
        ∀ F Ft : ShellGradientL2 P,
          IsShellStationaryGradient P a e F →
          IsShellStationaryGradient P (fun ω => (a ω).transpose) e Ft →
          eLpNorm (fun ω => (ν.1 / effectiveDiffusivity P hP m ν) *
            fixedCutoffEnergy F Ft e z n ω) (ENNReal.ofReal p) P.toMeasure ≤ ENNReal.ofReal Cp

/-- Corrector oscillation and Dirichlet correction decay at the fixed-class defect
exponent. -/
@[expose] def fcCorrectorDecayStmt : Prop :=
  ∀ (d : ℕ) [NeZero d] (cstar : ℝ), 0 < cstar →
    ∃ (A₁ cFC α CFC γ₀ : ℝ) (Cq : ℝ → ℝ) (nδ : ℝ → ℤ),
      1 ≤ A₁ ∧ Defect.fcDefectAt d A₁ 4 cFC α CFC Cq nδ ∧ 0 < γ₀ ∧ γ₀ ≤ 1 / 32 ∧
      ∀ p : ℝ, 1 ≤ p → ∃ Cp : ℝ, 0 < Cp ∧
      ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
      ∀ (P : ProbabilityMeasure (ShellSequence d)), ShellLaw d γ cstar P →
      ∀ (ν : {v : ℝ // 0 < v}) (m r : ℤ) (κ : ShellSequence d → Vec d → Mat d) G,
        isFixedCutoffField γ m r κ G →
        fixedCutoffCorrectorDecayAt (P := P) ν κ r α p Cp

/-- All five clauses at a common choice of the class, depth and moment constants. -/
@[expose] def fixedCutoffStmt : Prop :=
  ∀ (d : ℕ) [NeZero d] (cstar : ℝ), 0 < cstar →
    ∃ (A₁ cFC α CFC δ γ₀ c C : ℝ) (Cq Cp : ℝ → ℝ) (nδ : ℝ → ℤ),
      1 ≤ A₁ ∧ Defect.fcDefectAt d A₁ 4 cFC α CFC Cq nδ ∧
      0 < δ ∧ 0 < γ₀ ∧ γ₀ ≤ 1 / 32 ∧ 0 < c ∧ 0 < C ∧
      (∀ p : ℝ, 1 ≤ p → 0 < Cp p) ∧
      ∀ (γ : ℝ), 0 < γ → γ ≤ γ₀ →
      ∀ (P : ProbabilityMeasure (ShellSequence d)) (hP : ShellLaw d γ cstar P)
        (ν : {v : ℝ // 0 < v}) (m r : ℤ) (κ : ShellSequence d → Vec d → Mat d) G,
        isFixedCutoffField γ m r κ G →
        fixedCutoffMembershipAt P ν κ r G A₁ cFC ∧ fixedCutoffEllipticityAt hP ν r C ∧
        ∀ (hκ : IsStationarySkewField P κ (Real.sqrt (d : ℝ) * (3 : ℝ) ^ r))
          (hs : 0 < shellEffectiveConductivity (shellSkewCoeffLaw P ν hκ)),
          let s : {v : ℝ // 0 < v} := ⟨shellEffectiveConductivity (shellSkewCoeffLaw P ν hκ), hs⟩
          (∀ X, fixedCutoffDepthPropertiesAt hκ ν α δ c C s X) ∧
          (∀ (e z : Vec d), vecNormSq e = 1 →
            let a := fun ω => ν.1 • (1 : Mat d) + κ ω 0
            ∀ F Ft : ShellGradientL2 P,
              IsShellStationaryGradient P a e F →
              IsShellStationaryGradient P (fun ω => (a ω).transpose) e Ft →
              (∀ X : Vec d → ShellSequence d → ℕ∞,
                (∀ y ω, isFixedCutoffDepth (SpontaneousStochasticity.Defect.finiteRangeCoeffFamily hκ ν)
                  s r α δ y ω (X y ω)) → fixedCutoffBaseEnergyAt ν F Ft e z r s C X) ∧
              ∀ (n : ℤ), r ≤ n → ∀ p : ℝ, 1 ≤ p →
                eLpNorm (fun ω => (ν.1 / effectiveDiffusivity P hP m ν) *
                  fixedCutoffEnergy F Ft e z n ω) (ENNReal.ofReal p) P.toMeasure ≤
                    ENNReal.ofReal (Cp p)) ∧
          ∀ p : ℝ, 1 ≤ p → fixedCutoffCorrectorDecayAt (P := P) ν κ r α p (Cp p)

end SpontaneousStochasticity.Interfaces.Fixed
