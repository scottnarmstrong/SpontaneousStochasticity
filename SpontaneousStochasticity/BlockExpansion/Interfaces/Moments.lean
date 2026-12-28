module

public import SpontaneousStochasticity.Interfaces.Blocksetup
public import SpontaneousStochasticity.Grad.MeanDefect
public import SpontaneousStochasticity.Blocks.ClassMembership
public import SpontaneousStochasticity.Shell.Restrictions

/-! # Moments of the new shells, the old medium and local sums -/

@[expose] public section

namespace SpontaneousStochasticity.BlockExpansion

open MeasureTheory Homogenization Homogenization.Book.Ch02 Grad CoarseObservables
open Interfaces.Blocksetup
open scoped ENNReal Matrix.Norms.Elementwise

variable {d : ℕ} {γ cstar : ℝ} {P : ProbabilityMeasure (ShellSequence d)}

/-- A translated cube of integer scale. -/
noncomputable abbrev cube (z : Vec d) (j : ℤ) := openCube z ((3 : ℝ) ^ j)

/-- An annealed norm bound. Finiteness includes almost strong measurability. -/
def Moment {E : Type*} [TopologicalSpace E] [ENorm E]
    (P : ProbabilityMeasure (ShellSequence d)) (p C : ℝ) (X : ShellSequence d → E) : Prop :=
  eLpNorm X (ENNReal.ofReal p) P.toMeasure ≤ ENNReal.ofReal C

/-- The entire increment from m to m+h in units of the initial diffusivity. -/
noncomputable abbrev increment (hP : ShellLaw d γ cstar P) (ν : Set.Ioi (0 : ℝ)) (m h : ℤ) :=
  Blocks.normalizedUpperBlock P hP ν m h 0

/-- The first and second derivative sizes of the new field, weighted at m
even on cubes of a different scale. -/
noncomputable def derivativeSize (hP : ShellLaw d γ cstar P) (ν : Set.Ioi (0 : ℝ))
    (m h : ℤ) (U : Set (Vec d)) (ω : ShellSequence d) : ℝ≥0∞ :=
  forcingHolderGauge m 1 U (increment hP ν m h ω)

/-- Lemma 4.5. Both estimates hold up to five scales above the cutoff and
down to arbitrarily small cubes. -/
def shellMomentsStmt : Prop :=
  ∀ (d : ℕ) (cstar : ℝ), 2 ≤ d → 0 < cstar →
    ∃ C γ₀ : ℝ, 0 < C ∧ 0 < γ₀ ∧ γ₀ ≤ 1 / 32 ∧
    ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
    ∀ (P : ProbabilityMeasure (ShellSequence d)) (hP : ShellLaw d γ cstar P)
      (ν : Set.Ioi (0 : ℝ)) (p : ℝ), 1 ≤ p →
    ∀ m h j : ℤ, 1 ≤ h → (h : ℝ) ≤ γ⁻¹ → j ≤ m + 5 → ∀ z : Vec d,
      Moment P p (C * Real.sqrt (p * γ)) (derivativeSize hP ν m h (cube z j)) ∧
      Moment P p (C * Real.sqrt (p * γ * h)) (fun ω =>
        eLpNorm (fun x => matrixOperatorNorm (increment hP ν m h ω x)) ∞
          (volume.restrict (cube z j)))

/-- The cutoff in the coordinates of the cube centered at z. -/
noncomputable abbrev centeredFamily (ν : Set.Ioi (0 : ℝ)) (r : ℤ) (z : Vec d)
    (adj : Bool) (ω : ShellSequence d) :=
  blockCenteredCoeffFamily ν z (Blocks.retainedShellSum r ∅ ∅ ω)
    (Blocks.retainedShellSum_skew r ∅ ∅ ω) adj

/-- Lemma 4.7. The own-scale response and ellipticity, and the explicit
depth and moment dependence of the two larger-cube bounds. -/
def cutoffFieldsStmt : Prop :=
  ∀ (d : ℕ) (cstar : ℝ), 0 < cstar → ∀ hd : 2 ≤ d,
    letI : NeZero d := ⟨Nat.ne_of_gt (lt_of_lt_of_le Nat.zero_lt_two hd)⟩
    ∃ C γ₀ : ℝ, 0 < C ∧ 0 < γ₀ ∧ γ₀ ≤ 1 / 32 ∧
    ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
    ∀ (P : ProbabilityMeasure (ShellSequence d)) (hP : ShellLaw d γ cstar P)
      (r : ℤ) (ν : Set.Ioi (0 : ℝ)) (z : Vec d) (p : ℝ), 1 ≤ p → ∀ adj : Bool,
      let a := centeredFamily ν r z adj
      let S := effectiveDiffusivity P hP r ν
      let hκ := Blocks.retainedShellSum_cutoff_isStationarySkewField hP r
      let μ := if adj then shellSkewCoeffLaw P ν.1 (stationarySkewField_neg hκ)
        else shellSkewCoeffLaw P ν.1 hκ
      (∀ e : Vec d, vecNormSq e = 1 →
        Integrable (Book.Ch04.restrictionResponseJObservableCubeSet (originCube d r)
          ((Real.sqrt S.1)⁻¹ • e) (Real.sqrt S.1 • e)) μ ∧
        shellExpectedResponseAt μ r S.1 e ≤ C * γ) ∧
      Moment P p (C * p ^ 4) (fun ω =>
        relativeCoarseEllipticity (originCube d r) (a ω) (1/64) S) ∧
      ∀ k : ℕ, let Q := originCube d (r + k)
        Moment P p (C * 3 ^ (d * k) * p ^ 4)
          (fun ω => relativeCoarseEllipticity Q (a ω) (1/32) S) ∧
        Moment P p (C * 3 ^ (d * k) * p ^ 2 * Real.sqrt γ)
          (fun ω => HomogenizationErrorOnCube Q (1/32) .infinity (.finite 2)
            (a ω) (scalarMatrix S.1))

/-- The lattice of spacing three to the power j. -/
def OnGrid (j : ℤ) (y : Vec d) : Prop :=
  ∃ l : Fin d → ℤ, y = ((3 : ℝ) ^ j) • (fun i => (l i : ℝ))

/-- Lemma 5.2. Centered local sums at orders two and four. The finite supremum
is zero for the empty set and no common distribution is required. -/
def localSumsStmt : Prop :=
  ∀ d : ℕ, 2 ≤ d → ∃ C : ℝ, 0 < C ∧
    ∀ (γ cstar : ℝ) (P : ProbabilityMeasure (ShellSequence d)), ShellLaw d γ cstar P →
    ∀ (m : ℤ) (S : Finset (Vec d)), (∀ y ∈ S, OnGrid (m - 1) y) →
    ∀ p : ℝ≥0∞, p = 2 ∨ p = 4 →
    ∀ Y : Vec d → ShellSequence d → ℝ,
      (∀ y ∈ S, MemLp (Y y) p P.toMeasure ∧
        @Measurable _ _ (Shell.lowerSigma m (cube y (m + 2))) _ (Y y)) →
      eLpNorm (fun ω => ∑ y ∈ S, (Y y ω - ∫ ξ, Y y ξ ∂P.toMeasure)) p P.toMeasure ≤
        ENNReal.ofReal (C * Real.sqrt S.card) * S.sup (fun y => eLpNorm (Y y) p P.toMeasure)

end SpontaneousStochasticity.BlockExpansion
