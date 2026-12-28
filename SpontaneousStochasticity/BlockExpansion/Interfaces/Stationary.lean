module

public import SpontaneousStochasticity.BlockExpansion.FluxTest.Interface
public import SpontaneousStochasticity.Diffstat.Gradients
public import SpontaneousStochasticity.Compare.Translation
public import SpontaneousStochasticity.Riesz.ShellForcing
public import SpontaneousStochasticity.Riesz.RealCoordinates
public import SpontaneousStochasticity.Shell.Restrictions
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic

/-! # Stationary tests, gradients and the potential projection -/

@[expose] public section

namespace SpontaneousStochasticity.BlockExpansion

open MeasureTheory Homogenization Filter Grad Algsuperdiff.Frozen.Assumptions
open scoped ENNReal InnerProductSpace Topology

variable {d : ℕ} {γ cstar : ℝ} {P : ProbabilityMeasure (ShellSequence d)}

/-- False denotes the forward coefficient, true its transpose. -/
noncomputable def signedSkew (m : ℤ) (adj : Bool) (ω : ShellSequence d) (x : Vec d) : Mat d :=
  if adj then -Blocks.retainedShellSum m ∅ ∅ ω x else Blocks.retainedShellSum m ∅ ∅ ω x

/-- The coefficient of the cutoff equation for either sign. -/
noncomputable def coeff (ν : Set.Ioi (0 : ℝ)) (m : ℤ) (adj : Bool)
    (ω : ShellSequence d) (x : Vec d) : Mat d :=
  ν.1 • (1 : Mat d) + signedSkew m adj ω x

/-- The unique correction to the affine slope in the full potential space. -/
noncomputable def correction (hP : ShellLaw d γ cstar P) (ν : Set.Ioi (0 : ℝ))
    (r : ℤ) (adj : Bool) (e : Vec d) : ShellGradientL2 P :=
  let hκ := Blocks.retainedShellSum_cutoff_isStationarySkewField hP r
  if adj then Diffstat.stationaryCorrection hP (stationarySkewField_neg hκ) ν e
  else Diffstat.stationaryCorrection hP hκ ν e

/-- Proposition 4.3. The stationary gradient depends linearly on the slope,
uses only shells at or below the cutoff and has the stated flux and energy. -/
def stationaryGradientsStmt : Prop :=
  ∀ (d : ℕ) (γ cstar : ℝ) (P : ProbabilityMeasure (ShellSequence d))
    (hP : ShellLaw d γ cstar P) (r : ℤ) (ν : Set.Ioi (0 : ℝ)) (adj : Bool),
    let F := correction hP ν r adj
    let s := (effectiveDiffusivity P hP r ν : ℝ)
    IsLinearMap ℝ (fun e => Diffstat.stationaryFullGradient P e (F e)) ∧
    ∀ e : Vec d,
      let G := fun ω => HilbertVec.ofVec e + F e ω
      let J := shellSkewFlux ν.1 (signedSkew r adj) G
      IsShellStationaryGradient P (fun ω => coeff ν r adj ω 0) e (F e) ∧
      SolenoidalRealization P J ∧
      (∀ H : ShellGradientL2 P, H ∈ shellPotentialSpace P ⟨MeasurableSpace.pi, le_rfl⟩ →
        SolenoidalRealization P
          (shellSkewFlux ν.1 (signedSkew r adj) (fun ω => HilbertVec.ofVec e + H ω)) →
        H = F e) ∧
      @AEStronglyMeasurable _ _ _ (Shell.lowerSigma r Set.univ) _ G P.toMeasure ∧
      Integrable J P.toMeasure ∧ (∫ ω, J ω ∂P.toMeasure) = s • HilbertVec.ofVec e ∧
      Integrable (fun ω => ‖G ω‖ ^ 2) P.toMeasure ∧
      ν.1 * (∫ ω, ‖G ω‖ ^ 2 ∂P.toMeasure) = s * vecNormSq e

/-- Lemma 4.4. The stationary gradient multiplier commutes with shifts and
invariant conditional expectations, acts boundedly at every finite exponent
at least two and has the prescribed single-shell law of second moments. -/
def stationaryRieszStmt : Prop :=
  ∀ (d : ℕ), 2 ≤ d →
    (∀ (γ cstar : ℝ) (P : ProbabilityMeasure (ShellSequence d)) (hP : ShellLaw d γ cstar P),
      let Q := Compare.comparisonProjection P
      (∀ (F : ShellGradientL2 P) (i : Fin d), Riesz.rieszComplexCoordinate i (Q F) =
        Riesz.shellGradientMultiplier hP (fun j => Riesz.rieszComplexCoordinate j F) i) ∧
      (∀ (x : Vec d) (F : ShellGradientL2 P),
        Q (Compare.comparisonPullback hP x F) = Compare.comparisonPullback hP x (Q F)) ∧
      (∀ (m : {m : MeasurableSpace (ShellSequence d) // m ≤ MeasurableSpace.pi}),
        (∀ x : Vec d, @Measurable _ _ m.1 m.1 (ShellField.translateSequence x)) →
        ∀ F : ShellGradientL2 P, ∃ G : ShellGradientL2 P,
          ⇑G =ᵐ[P.toMeasure] P.toMeasure[⇑F | m.1] ∧
          ⇑(Q G) =ᵐ[P.toMeasure] P.toMeasure[⇑(Q F) | m.1]) ∧
      (∀ (k : ℤ) (e : Vec d) (he : Book.Ch02.vecNorm e = 1),
        let q := Q (Riesz.shellForcingL2 hP k e he)
        @AEStronglyMeasurable _ _ _ (Shell.restrictionSigma {k} Set.univ) _ (⇑q) P.toMeasure ∧
        (∫ ω, q ω ∂P.toMeasure) = 0 ∧
        ‖q‖ ^ 2 = (3 : ℝ) ^ (2 * γ * (k : ℝ)) * cstar * Real.log 3)) ∧
    ∀ p : ℝ, 2 ≤ p → ∃ C : ℝ, 0 < C ∧
      ∀ (γ cstar : ℝ) (P : ProbabilityMeasure (ShellSequence d)), ShellLaw d γ cstar P →
      ∀ F : ShellGradientL2 P, MemLp (⇑F) (ENNReal.ofReal p) P.toMeasure →
        let G := Compare.comparisonProjection P F
        MemLp (⇑G) (ENNReal.ofReal p) P.toMeasure ∧
        eLpNorm (⇑G) (ENNReal.ofReal p) P.toMeasure ≤
          ENNReal.ofReal C * eLpNorm (⇑F) (ENNReal.ofReal p) P.toMeasure

end SpontaneousStochasticity.BlockExpansion
