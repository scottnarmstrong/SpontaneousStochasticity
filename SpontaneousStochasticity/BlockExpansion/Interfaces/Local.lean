module

public import SpontaneousStochasticity.BlockExpansion.Interfaces.Moments
public import SpontaneousStochasticity.BlockExpansion.Interfaces.Stationary
public import SpontaneousStochasticity.PairingScaling.Normalize
public import SpontaneousStochasticity.Radial.Mollifier

/-! # Local estimates, stationary potentials and the normalized pairing -/

@[expose] public section

namespace SpontaneousStochasticity.BlockExpansion

open MeasureTheory Homogenization Pairing Interfaces.Common Algsuperdiff.Section4.Support
open Algsuperdiff.Frozen.Assumptions
open scoped ENNReal

variable {d : ℕ} {γ cstar : ℝ} {P : ProbabilityMeasure (ShellSequence d)}

/-- Fix one radial mollifier on the half ball in each dimension. -/
def IsKernel (ζ : Vec d → ℝ) : Prop :=
  ContDiff ℝ (⊤ : ℕ∞) ζ ∧ HasCompactSupport ζ ∧ (∀ x, 0 ≤ ζ x) ∧
  (∀ ⦃x y⦄, euclideanNorm x = euclideanNorm y → ζ x = ζ y) ∧
  tsupport ζ ⊆ {x | euclideanNorm x < (1/2 : ℝ)} ∧ (∫ x, ζ x) = 1

/-- Mollification of a vector field on the cube containing the kernel support. -/
noncomputable def smooth (ζ : Vec d → ℝ) (m : ℤ) (g : Vec d → Vec d) (x : Vec d) :
    HilbertVec d :=
  ∫ y in cube x m, Radial.radialMollifier ζ m (x - y) • HilbertVec.ofVec (g y)

/-- Mollified flux relative to the constant medium, in units of its diffusivity. -/
noncomputable def fluxError (ζ : Vec d → ℝ) (m : ℤ) (s : ℝ) (a : CoeffField d)
    (g : Vec d → Vec d) (z : Vec d) : HilbertVec d :=
  s⁻¹ • smooth ζ m (fun x => matVecMul (a x - scalarMatrix s) (g x)) z

/-- Spatial L² norm for normalized volume. -/
noncomputable def spatialL2 {E : Type*} [TopologicalSpace E] [ENorm E]
    (U : Set (Vec d)) (f : Vec d → E) : ℝ≥0∞ :=
  eLpNorm f 2 ((volume U)⁻¹ • volume.restrict U)

/-- The normalized square root of the local energy. -/
noncomputable def energy (ν s : ℝ) (U : Set (Vec d)) (g : Vec d → Vec d) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.sqrt (ν / s)) * spatialL2 U (HilbertVec.ofVec ∘ g)

/-- The load term of the Hölder pair norm. -/
noncomputable def loadSize (m : ℤ) (β s : ℝ) (U : Set (Vec d)) (F : Vec d → Vec d) : ℝ≥0∞ :=
  ENNReal.ofReal (s⁻¹ * (3 : ℝ) ^ ((1 - β) * (m : ℝ))) *
    pairingHolderSeminormOn U (1 - β) (HilbertVec.ofVec ∘ F)

/-- The local size Y of a function, its weak gradient and its load. -/
noncomputable def localSize (m : ℤ) (β ν s : ℝ) (U : Set (Vec d)) (u : Vec d → ℝ)
    (g F : Vec d → Vec d) : ℝ≥0∞ :=
  energy ν s U g + holderPairNorm m β s U u F

/-- A weak solution with a Hölder load. The solution itself need only be in H¹. -/
def Loaded {U : Set (Vec d)} (a : CoeffField d) (β : ℝ) (u : H1Function U)
    (F : Vec d → Vec d) : Prop :=
  pairingHolderSeminormOn (closure U) (1 - β) (HilbertVec.ofVec ∘ F) < ∞ ∧
    IsDivFormWeakSolutionOn a U u F

/-- Bound the local size using a continuous representative of the solution. -/
def InteriorBound {U : Set (Vec d)} (m : ℤ) (β ν s : ℝ) (V : Set (Vec d))
    (u : H1Function U) (F : Vec d → Vec d) (B : ℝ≥0∞) : Prop :=
  ∃ v : Vec d → ℝ, ContinuousOn v (closure V) ∧ v =ᵐ[volume.restrict V] u.toFun ∧
    localSize m β ν s V v u.grad F ≤ B

/-- The three simultaneous conclusions of Lemma 4.13 for one coefficient. -/
def LocalBounds (ζ : Vec d → ℝ) (m : ℤ) (β ν s C M D : ℝ) (z : Vec d)
    (a : CoeffField d) : Prop :=
  let Q := fun i : ℤ => cube z (m + i)
  (∀ (u : H1Function (Q 2)) (F : Vec d → Vec d), Loaded a β u F →
    InteriorBound m β ν s (Q 1) u F (ENNReal.ofReal M *
      (ENNReal.ofReal ((3 : ℝ) ^ (-m)) *
        spatialL2 (Q 2) (fun x => u.toFun x - volumeAverage (Q 2) u.toFun) +
        loadSize m β s (Q 2) F))) ∧
  (∀ (u : H1Function (Q 1)) (F : Vec d → Vec d), Loaded a β u F →
    ‖fluxError ζ m s a u.grad z‖ₑ ≤
      ENNReal.ofReal (C * D) * energy ν s (Q 1) u.grad +
      ENNReal.ofReal (C * (1 + D ^ 2)) * loadSize m β s (Q 1) F) ∧
  ∀ i : ℤ, i = 1 ∨ i = 3 →
    ∀ (u : H1Function (Q (i + 2))) (F : Vec d → Vec d), Loaded a β u F →
      InteriorBound m β ν s (Q i) u F (ENNReal.ofReal M *
        (spatialL2 (Q (i + 1)) (smooth ζ m u.grad) +
          ENNReal.ofReal D * energy ν s (Q (i + 2)) u.grad + loadSize m β s (Q (i + 2)) F))

/-- Lemma 4.13. One multiplier and one defect control both orientations and
all solutions simultaneously by oscillation, flux and mollified gradient. -/
def localEstimatesStmt : Prop :=
  ∀ (d : ℕ) (cstar : ℝ), 0 < cstar → ∀ hd : 2 ≤ d,
    letI : NeZero d := ⟨Nat.ne_of_gt (lt_of_lt_of_le Nat.zero_lt_two hd)⟩
    ∀ R : ℝ, isCutoffPairingRegularityConstant d cstar R →
    ∀ ζ : Vec d → ℝ, IsKernel ζ →
    ∃ C γ₀ : ℝ, 0 < C ∧ 0 < γ₀ ∧ γ₀ ≤ 1 / 32 ∧ R * Real.sqrt γ₀ ≤ 1/4 ∧
    ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
    ∀ (P : ProbabilityMeasure (ShellSequence d)) (hP : ShellLaw d γ cstar P)
      (m : ℤ) (ν : Set.Ioi (0 : ℝ)) (z : Vec d),
    ∃ M D : ShellSequence d → ℝ, Measurable M ∧ Measurable D ∧
      (∀ ω, 1 ≤ M ω ∧ 0 ≤ D ω) ∧ Moment P 64 C M ∧
      (∀ p : ℝ, 1 ≤ p → Moment P p (C * p ^ 2 * Real.sqrt γ) D) ∧
      ∀ᵐ ω ∂P.toMeasure, ∀ adj : Bool,
        LocalBounds ζ m (R * Real.sqrt γ) ν (effectiveDiffusivity P hP m ν)
          C (M ω) (D ω) z (coeff ν m adj ω)

/-- Realization of the full stationary gradient of the signed cutoff. -/
noncomputable abbrev gradient (hP : ShellLaw d γ cstar P) (ν : Set.Ioi (0 : ℝ))
    (r : ℤ) (adj : Bool) (e : Vec d) :=
  blockGradientRealization e (correction hP ν r adj e)

/-- An H¹ realization with the indicated values, weak gradient and load. -/
def Solves (a : CoeffField d) (U : Set (Vec d)) (v : Vec d → ℝ)
    (g F : Vec d → Vec d) : Prop :=
  ∃ w : H1Function U, w.toFun =ᵐ[volume.restrict U] v ∧
    w.grad =ᵐ[volume.restrict U] g ∧ IsDivFormWeakSolutionOn a U w F

/-- A continuous stationary potential pinned at the origin. Its values use only
the shells up to its cutoff. -/
def Pinned (hP : ShellLaw d γ cstar P) (ν : Set.Ioi (0 : ℝ)) (r : ℤ) (adj : Bool)
    (e : Vec d) (v : ShellSequence d → Vec d → ℝ) : Prop :=
  Measurable (Function.uncurry v) ∧
  (∀ x, @Measurable _ _ (Shell.lowerSigma r Set.univ) _ (fun ω => v ω x)) ∧
  ∀ᵐ ω ∂P.toMeasure, Continuous (v ω) ∧ v ω 0 = 0 ∧
    ∀ N : ℕ+, Solves (coeff ν r adj ω) (triadicCube d N) (v ω) (gradient hP ν r adj e ω) 0

/-- Lemma 4.14. For either sign, the normalized energy and Hölder seminorm on
the cube five scales above m have a bounded 32nd moment throughout the cutoff interval. -/
def belowCutoffStmt : Prop :=
  ∀ (d : ℕ) (cstar : ℝ), 0 < cstar → ∀ hd : 2 ≤ d,
    letI : NeZero d := ⟨Nat.ne_of_gt (lt_of_lt_of_le Nat.zero_lt_two hd)⟩
    ∀ R : ℝ, isCutoffPairingRegularityConstant d cstar R →
    ∃ C γ₀ : ℝ, 0 < C ∧ 0 < γ₀ ∧ γ₀ ≤ 1 / 32 ∧ R * Real.sqrt γ₀ ≤ 1/4 ∧
    ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
    ∀ (P : ProbabilityMeasure (ShellSequence d)) (hP : ShellLaw d γ cstar P)
      (ν : Set.Ioi (0 : ℝ)) (m r : ℤ), m ≤ r → ((r - m : ℤ) : ℝ) ≤ (Real.sqrt γ)⁻¹ →
    ∀ (adj : Bool) (e : Vec d), Book.Ch02.vecNorm e = 1 →
      (∃ v, Pinned hP ν r adj e v) ∧
      ∀ v, Pinned hP ν r adj e v → ∀ z : Vec d,
        Moment P 32 C (fun ω => localSize m (R * Real.sqrt γ) ν (effectiveDiffusivity P hP m ν)
          (cube z (m + 5)) (v ω) (gradient hP ν r adj e ω) 0)

/-- Lemma 4.15. Mollification at the cutoff brings the gradient within order
square root of the disorder of its unit slope in the 24th moment norm. -/
def mollifiedGradientStmt : Prop :=
  ∀ (d : ℕ) (cstar : ℝ), 0 < cstar → 2 ≤ d →
    ∀ ζ : Vec d → ℝ, IsKernel ζ →
    ∃ C γ₀ : ℝ, 0 < C ∧ 0 < γ₀ ∧ γ₀ ≤ 1 / 32 ∧
    ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
    ∀ (P : ProbabilityMeasure (ShellSequence d)) (hP : ShellLaw d γ cstar P)
      (m : ℤ) (ν : Set.Ioi (0 : ℝ)) (adj : Bool) (e : Vec d), Book.Ch02.vecNorm e = 1 →
    ∀ x : Vec d, Moment P 24 (C * Real.sqrt γ) (fun ω =>
      smooth ζ m (gradient hP ν m adj e ω) x - HilbertVec.ofVec e)

/-- An unnormalized solution and load at the pairing scale. -/
def PairAt {U : Set (Vec d)} (a : CoeffField d) (m : ℤ) (β s : ℝ) (u : H1Function U)
    (F : Vec d → Vec d) : Prop :=
  ContinuousOn u.toFun (closure U) ∧ ContinuousOn F (closure U) ∧
  holderPairNorm m β s U u.toFun F < ∞ ∧ IsDivFormWeakSolutionOn a U u F

/-- Lemma 4.16. The local score is observable in the enlarged cube, is
translation covariant, has uniformly bounded fourth moment norm and scales
with both pair norms and the full test size. -/
def pairingStmt : Prop :=
  ∀ (d : ℕ) (cstar : ℝ), 0 < cstar → ∀ hd : 2 ≤ d,
    letI : NeZero d := ⟨Nat.ne_of_gt (lt_of_lt_of_le Nat.zero_lt_two hd)⟩
    ∀ R : ℝ, isCutoffPairingRegularityConstant d cstar R →
    ∃ C γ₀ : ℝ, 0 < C ∧ 0 < γ₀ ∧ γ₀ ≤ 1 / 32 ∧ R * Real.sqrt γ₀ ≤ 1/4 ∧
    ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
    ∀ (P : ProbabilityMeasure (ShellSequence d)) (hP : ShellLaw d γ cstar P)
      (r : ℤ) (ν : Set.Ioi (0 : ℝ)) (z : Vec d),
      let X := localPairingRandomScore hP R r ν
      let U := cube z (r + 1)
      let Q := cube z r
      let β := R * Real.sqrt γ
      let s := (effectiveDiffusivity P hP r ν : ℝ)
      @Measurable _ _ (Shell.lowerSigma r U) _ (X z) ∧
      (∀ ω, X z ω = X 0 (ShellField.translateSequence z ω)) ∧
      (∫⁻ ω, (X z ω) ^ 4 ∂P.toMeasure) ^ (1 / 4 : ℝ) = localPairingFourthMoment hP R r ν ∧
      localPairingFourthMoment hP R r ν ≤ ENNReal.ofReal C ∧
      ∀ᵐ ω ∂P.toMeasure, X z ω < ∞ ∧
        ∀ (u v : H1Function U) (F G : Vec d → Vec d) (φ : Vec d → ℝ),
        PairAt (coeff ν r false ω) r β s u F → PairAt (coeff ν r true ω) r β s v G →
        ContDiff ℝ 1 φ → HasCompactSupport φ → tsupport φ ⊆ Q →
        IntegrableOn (fun x => φ x * vecDot (u.grad x) (v.grad x)) Q ∧
        ENNReal.ofReal |ν.1 * volumeAverage Q (fun x => φ x * vecDot (u.grad x) (v.grad x))| ≤
          PairingScaling.pairingTestSize r φ * ENNReal.ofReal s *
          holderPairNorm r β s U u.toFun F * holderPairNorm r β s U v.toFun G * X z ω

end SpontaneousStochasticity.BlockExpansion
