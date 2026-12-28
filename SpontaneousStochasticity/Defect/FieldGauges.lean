module

public import SpontaneousStochasticity.Defect.Translation
import SpontaneousStochasticity.Ergodic.ShellStationarity
import Homogenization.Book.Ch04.Theorems.WidetildeTheta

/-! # Measurability and stationarity of the finite-cutoff gauges -/

public section

namespace SpontaneousStochasticity.Defect

open Homogenization (Mat Vec TriadicCube RegCoeffField originCube cubeSet triadicCubeShift
  translateReg scalarMatrix)
open Homogenization.Book.Ch02
open Homogenization.Book.Ch04 (triadicCoeffFamilyOfAELocallyUniformlyEllipticField
  AELocallyUniformlyEllipticField LambdaSqCoeffField lambdaSqCoeffField)
open Algsuperdiff.Frozen.Assumptions (ShellField)
open CoarseObservables (relativeCoarseEllipticity)
open Grad MeasureTheory
open scoped ENNReal

variable {d : ℕ} [NeZero d] {P : ProbabilityMeasure (ShellSequence d)}
  {κ : ShellSequence d → Vec d → Mat d} {ρ : ℝ}

/-- Recentring the cube is equivalent, sample by sample, to applying the
stationary translation on the original shell sample. -/
theorem finiteCutoff_field_gauges_translate (hκ : Blocks.IsStationarySkewField P κ ρ)
    (ν : {v : ℝ // 0 < v}) (Q : TriadicCube d) (s : ℝ) (s₀ : {r : ℝ // 0 < r})
    (ω : ShellSequence d) :
    let F := finiteRangeCoeffFamily hκ ν ω
    let G := finiteRangeCoeffFamily hκ ν (ShellField.translateSequence (triadicCubeShift Q) ω)
    let Q₀ := originCube d Q.scale
    relativeCoarseEllipticity Q F s s₀ = relativeCoarseEllipticity Q₀ G s s₀ ∧
      HomogenizationErrorOnCube Q s .infinity (.finite 2) F (scalarMatrix s₀) =
        HomogenizationErrorOnCube Q₀ s .infinity (.finite 2) G (scalarMatrix s₀) := by
  let a (ω : ShellSequence d) := skewRegCoeff ν (shellSkewContinuous hκ.2.1 ω)
  let ha (ω : ShellSequence d) : AELocallyUniformlyEllipticField (a ω) :=
    skewRegCoeff_locallyUniformlyElliptic ν ν.2 (shellSkewContinuous hκ.2.1 ω) (hκ.2.2.1 ω)
  let z := triadicCubeShift Q
  have he : a (ShellField.translateSequence z ω) = translateReg z (a ω) := by
    apply RegCoeffField.ext
    intro x
    change ν.1 • (1 : Mat d) + κ (ShellField.translateSequence z ω) x =
      ν.1 • (1 : Mat d) + κ ω (x + z)
    rw [hκ.2.2.2.1]
  have hG : ∀ ht : AELocallyUniformlyEllipticField (translateReg z (a ω)),
      finiteRangeCoeffFamily hκ ν (ShellField.translateSequence z ω) =
        triadicCoeffFamilyOfAELocallyUniformlyEllipticField (translateReg z (a ω)) ht := by
    intro ht
    change triadicCoeffFamilyOfAELocallyUniformlyEllipticField (a (ShellField.translateSequence z ω)) _ = _
    congr 1
  have ht := he ▸ ha (ShellField.translateSequence z ω)
  have h := finiteCutoff_gauges_translate Q (a ω) (ha ω) ht s s₀
  dsimp only at h ⊢
  rw [hG ht]
  exact h

/-- The order-one relative ellipticity is a.e. strongly measurable at
each prescribed cube. -/
theorem finiteCutoff_ellipticity_aestronglyMeasurable (hκ : Blocks.IsStationarySkewField P κ ρ)
    (ν : {v : ℝ // 0 < v}) (Q : TriadicCube d) {s : ℝ} (hs : 0 < s) (s₀ : {r : ℝ // 0 < r}) :
    AEStronglyMeasurable (fun ω => relativeCoarseEllipticity Q (finiteRangeCoeffFamily hκ ν ω) s s₀)
      P.toMeasure := by
  let a (ω : ShellSequence d) := skewRegCoeff ν (shellSkewContinuous hκ.2.1 ω)
  let μ := shellSkewCoeffLaw P ν hκ
  have ha : Measurable a := (measurable_skewRegCoeff ν).comp (measurable_shellSkewContinuous hκ)
  have hC := shellSkewCoeffLaw_carrier ν.1 ν.2 hκ
  have hu := (hC.aemeasurable_LambdaSqCoeffField_finite_one Q hs).aestronglyMeasurable.comp_measurable ha
  have hl := (hC.aemeasurable_lambdaSqCoeffField_finite_one_inv Q hs).aestronglyMeasurable.comp_measurable ha
  refine ((hu.const_mul (s₀ : ℝ)⁻¹).add (hl.const_mul (s₀ : ℝ))).congr ?_
  filter_upwards with ω
  have he := skewRegCoeff_locallyUniformlyElliptic ν ν.2 (shellSkewContinuous hκ.2.1 ω) (hκ.2.2.1 ω)
  change (s₀ : ℝ)⁻¹ * LambdaSqCoeffField Q s (.finite 1) (a ω) +
    (s₀ : ℝ) * (lambdaSqCoeffField Q s (.finite 1) (a ω))⁻¹ = _
  unfold LambdaSqCoeffField lambdaSqCoeffField
  rw [dite_eq_left he, dite_eq_left he]
  rfl

/-- All (L^p) norms of the relative ellipticity transfer to an arbitrary
tile of the same scale. -/
theorem finiteCutoff_ellipticity_eLpNorm_eq_origin {γ cstar : ℝ} (hP : ShellLaw d γ cstar P)
    (hκ : Blocks.IsStationarySkewField P κ ρ) (ν : {v : ℝ // 0 < v})
    (Q : TriadicCube d) {s : ℝ} (hs : 0 < s) (s₀ : {r : ℝ // 0 < r}) (p : ℝ≥0∞) :
    eLpNorm (fun ω => relativeCoarseEllipticity Q (finiteRangeCoeffFamily hκ ν ω) s s₀) p P.toMeasure =
      eLpNorm (fun ω => relativeCoarseEllipticity (originCube d Q.scale)
        (finiteRangeCoeffFamily hκ ν ω) s s₀) p P.toMeasure := by
  let Z (ω : ShellSequence d) := relativeCoarseEllipticity (originCube d Q.scale)
    (finiteRangeCoeffFamily hκ ν ω) s s₀
  have hZ : AEStronglyMeasurable Z P.toMeasure :=
    finiteCutoff_ellipticity_aestronglyMeasurable hκ ν (originCube d Q.scale) hs s₀
  have he :
      (fun ω => relativeCoarseEllipticity Q (finiteRangeCoeffFamily hκ ν ω) s s₀) =
        Z ∘ ShellField.translateSequence (triadicCubeShift Q) := by
    funext ω
    exact (finiteCutoff_field_gauges_translate hκ ν Q s s₀ ω).1
  rw [he]
  exact eLpNorm_comp_measurePreserving hZ (Ergodic.shellLaw_measurePreserving_translate hP _)

end SpontaneousStochasticity.Defect
