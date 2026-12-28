module

public import SpontaneousStochasticity.BlockExpansion.Interfaces.Local
public import SpontaneousStochasticity.BlockExpansion.Interfaces.Rows

/-! # The expansion at the lower cutoff and its conditional mean -/

@[expose] public section

namespace SpontaneousStochasticity.BlockExpansion

open MeasureTheory Homogenization Grad Interfaces.Common Interfaces.Blocksetup
open scoped ENNReal InnerProductSpace

variable {d : ℕ} {γ cstar : ℝ} {P : ProbabilityMeasure (ShellSequence d)}

/-- The sign multiplying the skew part. -/
def orientation (adj : Bool) : ℝ := if adj then -1 else 1

/-- An identity with minus the potential projection. Both sides are represented
in probability L², even if an input to the spatial averaging was only locally in L². -/
def NegProjection (P : ProbabilityMeasure (ShellSequence d))
    (X Y : ShellSequence d → HilbertVec d) : Prop :=
  ∃ F : ShellGradientL2 P, ⇑F =ᵐ[P.toMeasure] Y ∧
    X =ᵐ[P.toMeasure] ⇑(-Compare.comparisonProjection P F)

/-- The data of the expansion consist of the two pinned potentials and
the basis potentials at the lower cutoff. -/
structure Expansion (hP : ShellLaw d γ cstar P) where
  ν : Set.Ioi (0 : ℝ)
  m : ℤ
  h : ℤ
  lower : 1 ≤ h
  upper : (h : ℝ) ≤ (Real.sqrt γ)⁻¹
  adj : Bool
  e : Vec d
  unit : Book.Ch02.vecNorm e = 1
  u : ShellSequence d → Vec d → ℝ
  v : ShellSequence d → Vec d → ℝ
  basis : Fin d → ShellSequence d → Vec d → ℝ
  old : Pinned hP ν m adj e u
  top : Pinned hP ν (m + h) adj e v
  axes : ∀ i, Pinned hP ν m adj (basisVec i) (basis i)

namespace Expansion

variable {hP : ShellLaw d γ cstar P} (b : Expansion hP)

noncomputable abbrev s := (effectiveDiffusivity P hP b.m b.ν : ℝ)
noncomputable abbrev H := increment hP b.ν b.m b.h
noncomputable abbrev Q (i : ℤ) := cube (0 : Vec d) (b.m + i)
noncomputable abbrev a := coeff (d := d) b.ν b.m b.adj
noncomputable abbrev du := gradient hP b.ν b.m b.adj b.e
noncomputable abbrev dv := gradient hP b.ν (b.m + b.h) b.adj b.e
noncomputable abbrev w := b.v - b.u
noncomputable abbrev dw := b.dv - b.du

/-- The load after changing the coefficient from the upper to the lower cutoff. -/
noncomputable def load (f : ShellSequence d → Vec d → ℝ) (ω : ShellSequence d)
    (x : Vec d) : Vec d :=
  (orientation b.adj * b.s * f ω x) • blockColumnDivergence (b.H ω) x

/-- The first variation of the slope, evaluated at the origin. -/
noncomputable def q : ShellGradientL2 P :=
  (-orientation b.adj) • Compare.comparisonProjection P
    (Compare.comparisonUpperForcing hP b.ν b.m b.h 0 b.e b.unit)

/-- The remainder after freezing the slope of the first variation at zero. -/
noncomputable def remainder (ω : ShellSequence d) (x : Vec d) : ℝ :=
  b.w ω x - ∑ i, (b.q ω).toVec i * b.basis i ω x

noncomputable def remainderGrad (ω : ShellSequence d) (x : Vec d) : Vec d :=
  b.dw ω x - ∑ i, (b.q ω).toVec i • gradient hP b.ν b.m b.adj (basisVec i) ω x

/-- The old coefficient's flux error at the origin. -/
noncomputable def J (ζ : Vec d → ℝ) (g : ShellSequence d → Vec d → Vec d)
    (ω : ShellSequence d) : HilbertVec d :=
  fluxError ζ b.m b.s (b.a ω) (g ω) 0

/-- The new coefficient times the gradient, averaged at the origin. -/
noncomputable def newFlux (ζ : Vec d → ℝ) (g : ShellSequence d → Vec d → Vec d)
    (ω : ShellSequence d) : HilbertVec d :=
  smooth ζ b.m (fun x => matVecMul (b.H ω x) (g ω x)) 0

/-- The second order term before taking the conditional expectation. -/
noncomputable def quadratic (ω : ShellSequence d) : HilbertVec d :=
  HilbertVec.ofVec (matVecMul (b.H ω 0) (b.q ω).toVec)

noncomputable abbrev Y (β : ℝ) (i : ℤ) (f : ShellSequence d → Vec d → ℝ)
    (g F : ShellSequence d → Vec d → Vec d) (ω : ShellSequence d) :=
  localSize b.m β b.ν b.s (b.Q i) (f ω) (g ω) (F ω)

/-- The old-shell conditional mean of a potential, its gradient and its load.
Continuous versions are specified at each point. The weak gradient is the stationary
realization of the conditional gradient at the origin. -/
def MeanPair (w : ShellSequence d → Vec d → ℝ) (g F : ShellSequence d → Vec d → Vec d) : Prop :=
  Measurable (Function.uncurry w) ∧ Measurable (Function.uncurry F) ∧
  (∀ᵐ ω ∂P.toMeasure, ContinuousOn (w ω) (closure (b.Q 5)) ∧
    ContinuousOn (F ω) (closure (b.Q 5))) ∧
  (∀ x ∈ closure (b.Q 5),
    Integrable (fun ω => b.w ω x) P.toMeasure ∧
    Integrable (fun ω => b.load b.v ω x) P.toMeasure ∧
    (fun ω => w ω x) =ᵐ[P.toMeasure] P.toMeasure[fun ω => b.w ω x | Shell.lowerSigma b.m Set.univ] ∧
    (fun ω => F ω x) =ᵐ[P.toMeasure] P.toMeasure[fun ω => b.load b.v ω x | Shell.lowerSigma b.m Set.univ]) ∧
  ∃ G : ShellGradientL2 P,
    ⇑G =ᵐ[P.toMeasure] P.toMeasure[fun ω => HilbertVec.ofVec (b.dw ω 0) | Shell.lowerSigma b.m Set.univ] ∧
    g = fun ω x => (shellRealization G ω x).toVec

end Expansion

/-- Common quantifiers for the successive moment estimates in Proposition 5.1. -/
def AcrossBlock (claim : ∀ {d : ℕ} {γ cstar : ℝ} {P : ProbabilityMeasure (ShellSequence d)}
    {hP : ShellLaw d γ cstar P}, ℝ → ℝ → (Vec d → ℝ) → Expansion hP → Prop) : Prop :=
  ∀ (d : ℕ) (cstar : ℝ), 0 < cstar → ∀ hd : 2 ≤ d,
    letI : NeZero d := ⟨Nat.ne_of_gt (lt_of_lt_of_le Nat.zero_lt_two hd)⟩
    ∀ R : ℝ, isCutoffPairingRegularityConstant d cstar R →
    ∀ ζ : Vec d → ℝ, IsKernel ζ →
    ∃ C γ₀ : ℝ, 0 < C ∧ 0 < γ₀ ∧ γ₀ ≤ 1 / 32 ∧ R * Real.sqrt γ₀ ≤ 1/4 ∧
    ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
    ∀ (P : ProbabilityMeasure (ShellSequence d)) (hP : ShellLaw d γ cstar P)
      (b : Expansion hP), claim C (R * Real.sqrt γ) ζ b

/-- Proposition 5.1, Step 1. The difference solves the loaded equation.
Projection after smoothing controls the difference at orders 24 and 16. -/
def projectedDifferenceStmt : Prop :=
  AcrossBlock fun {_ γ _ P _} C β ζ b =>
    let F := b.load b.v
    let B := C * Real.sqrt (γ * b.h)
    (∀ᵐ ω ∂P.toMeasure, Solves (b.a ω) (b.Q 5) (b.w ω) (b.dw ω) (F ω)) ∧
    Moment P 24 (C * Real.sqrt γ) (fun ω => loadSize b.m β b.s (b.Q 5) (F ω)) ∧
    NegProjection P (fun ω => smooth ζ b.m (b.dw ω) 0)
      (fun ω => b.J ζ b.dw ω + orientation b.adj • b.newFlux ζ b.dv ω) ∧
    (∀ x, Moment P 24 B (fun ω => smooth ζ b.m (b.dw ω) x)) ∧
    Moment P 16 B (b.Y β 3 b.w b.dw F)

/-- Proposition 5.1, Step 2. First-order expansion and variation of the
centered slope, which depends only on the new shells. -/
def firstVariationStmt : Prop :=
  AcrossBlock fun {_ γ _ P hP} C _ ζ b =>
    let q := b.q
    let A := C * Real.sqrt γ
    @AEStronglyMeasurable _ _ _ (Shell.restrictionSigma (Set.Ioc b.m (b.m + b.h)) Set.univ)
      _ (⇑q) P.toMeasure ∧
    (∫ ω, q ω ∂P.toMeasure) = 0 ∧
    ‖q‖ ^ 2 = Compare.comparisonVariance P hP b.ν b.m b.h 0 ∧
    Moment P 64 (C * Real.sqrt (γ * b.h)) (⇑q) ∧
    (∀ x, Moment P 12 A (fun ω => smooth ζ b.m (b.dw ω) x - shellRealization q ω x)) ∧
    ∀ x ∈ b.Q 4, Moment P 24 A (fun ω => shellRealization q ω x - q ω)

/-- Proposition 5.1, Step 3. Subtraction of the old potential with the
frozen first-order slope gives a remainder of order square root of the disorder. -/
def remainderStmt : Prop :=
  AcrossBlock fun {_ γ _ P _} C β _ b =>
    let F := b.load b.v
    (∀ᵐ ω ∂P.toMeasure, Solves (b.a ω) (b.Q 5) (b.remainder ω) (b.remainderGrad ω) (F ω)) ∧
    Moment P 8 (C * Real.sqrt γ) (b.Y β 3 b.remainder b.remainderGrad F)

/-- Proposition 5.1, Step 4. The conditional equation has a second-order
load. Both the frozen linear potential and the old potential times the
new divergence disappear on conditioning. -/
def conditionalEquationStmt : Prop :=
  AcrossBlock fun {_ γ _ P _} C β _ b =>
    ∃ w g F, b.MeanPair w g F ∧
      (∀ᵐ ω ∂P.toMeasure, Solves (b.a ω) (b.Q 5) (w ω) (g ω) (F ω)) ∧
      eLpNorm (fun ω => spatialL2 (b.Q 5) (b.w ω) +
        spatialL2 (b.Q 5) (HilbertVec.ofVec ∘ b.dw ω) +
        (⨆ x ∈ closure (b.Q 5), ‖HilbertVec.ofVec (b.load b.v ω x)‖ₑ)) 2 P.toMeasure < ∞ ∧
      (∀ x ∈ closure (b.Q 5), Integrable (fun ω => b.remainder ω x) P.toMeasure ∧
        Integrable (fun ω => b.load b.w ω x) P.toMeasure ∧
        (fun ω => w ω x) =ᵐ[P.toMeasure] P.toMeasure[fun ω => b.remainder ω x | Shell.lowerSigma b.m Set.univ] ∧
        (fun ω => F ω x) =ᵐ[P.toMeasure] P.toMeasure[fun ω => b.load b.w ω x | Shell.lowerSigma b.m Set.univ]) ∧
      Moment P 8 (C * Real.sqrt γ) (b.Y β 3 w g 0) ∧
      Moment P 12 (C * γ * Real.sqrt b.h) (fun ω => loadSize b.m β b.s (b.Q 3) (F ω))

/-- Proposition 5.1, Step 4. The quadratic flux has constant conditional mean.
After projection only the flux error and the difference from the quadratic term remain. -/
def conditionalGradientStmt : Prop :=
  AcrossBlock fun {_ γ _ P _} C β ζ b =>
    let T := b.newFlux ζ b.dw - b.quadratic
    let B := C * γ * Real.sqrt b.h
    ∀ w g F, b.MeanPair w g F →
      Integrable (b.newFlux ζ b.du) P.toMeasure ∧ Integrable b.quadratic P.toMeasure ∧
      P.toMeasure[b.newFlux ζ b.du | Shell.lowerSigma b.m Set.univ] =ᵐ[P.toMeasure] 0 ∧
      P.toMeasure[b.quadratic | Shell.lowerSigma b.m Set.univ] =ᵐ[P.toMeasure] (fun _ => ∫ ω, b.quadratic ω ∂P.toMeasure) ∧
      Integrable (b.J ζ b.dw) P.toMeasure ∧
      P.toMeasure[b.J ζ b.dw | Shell.lowerSigma b.m Set.univ] =ᵐ[P.toMeasure] b.J ζ g ∧
      Moment P 8 B T ∧ Moment P 6 B (b.J ζ g) ∧
      NegProjection P (fun ω => smooth ζ b.m (g ω) 0)
        (fun ω => b.J ζ g ω + orientation b.adj • (P.toMeasure[T | Shell.lowerSigma b.m Set.univ] ω)) ∧
      (∀ x, Moment P 6 B (fun ω => smooth ζ b.m (g ω) x)) ∧
      Moment P 4 B (b.Y β 1 w g F)

/-- Proposition 5.1, Steps 5 and 6. The two mixed products are small. The
quadratic product contributes the old pairing times the signed variance.
The forward energy estimate has no local pairing factor. -/
def expansionPairingStmt : Prop :=
  ∀ (d : ℕ) (cstar : ℝ), 0 < cstar → ∀ hd : 2 ≤ d,
    letI : NeZero d := ⟨Nat.ne_of_gt (lt_of_lt_of_le Nat.zero_lt_two hd)⟩
    ∀ R : ℝ, isCutoffPairingRegularityConstant d cstar R →
    ∃ C γ₀ : ℝ, 0 < C ∧ 0 < γ₀ ∧ γ₀ ≤ 1 / 32 ∧
    ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
    ∀ (P : ProbabilityMeasure (ShellSequence d)) (hP : ShellLaw d γ cstar P)
      (ν : Set.Ioi (0 : ℝ)) (m h : ℤ), 1 ≤ h → (h : ℝ) ≤ (Real.sqrt γ)⁻¹ →
    ∀ e : Vec d, Book.Ch02.vecNorm e = 1 → ∀ adj : Bool,
      let U := fun a => Diffstat.stationaryFullGradient P e (correction hP ν m a e)
      let W := fun a => correction hP ν (m+h) a e - correction hP ν m a e
      let μ := Compare.comparisonVariance P hP ν m h 0
      let ρ := Pairing.localPairingFourthMoment hP R m ν
      ρ < ∞ ∧ ν.1 * (|⟪U false, W adj⟫_ℝ| + |⟪W false, U adj⟫_ℝ| +
        |⟪W false, W adj⟫_ℝ - orientation adj * μ * ⟪U false, U adj⟫_ℝ|) ≤
          C * γ * Real.sqrt h * (effectiveDiffusivity P hP m ν : ℝ) *
            (if adj then ρ.toReal else 1)

end SpontaneousStochasticity.BlockExpansion
