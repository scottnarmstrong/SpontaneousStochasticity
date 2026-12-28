module

public import SpontaneousStochasticity.Blocks.FieldClass
public import Homogenization.Book.Ch04.RestrictionLaw
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
import SpontaneousStochasticity.CoarseObservables.MatrixContinuity
import SpontaneousStochasticity.Ergodic.ShellStationarity
import Homogenization.Probability.RegCoeffField.Endomorphisms
import Homogenization.HighContrast.Corridor.PhaseComparison.Measurability
import Mathlib.MeasureTheory.Function.LocallyIntegrable

/-! # The restriction law of a stationary skew coefficient

The sample fields are continuous, so positive viscosity gives local
uniform ellipticity. Their continuous-path law induces the regular-field
law used for the coarse-grained observables.
-/

public section

namespace SpontaneousStochasticity.Grad

open Homogenization Homogenization.Book Algsuperdiff.Frozen.Assumptions
  MeasureTheory Filter
open scoped ENNReal Matrix.Norms.Elementwise

local instance (d : ℕ) : SecondCountableTopology (Mat d) :=
  inferInstanceAs (SecondCountableTopology (Fin d → Fin d → ℝ))

variable {d : ℕ} {gamma cstar : ℝ} {P : ProbabilityMeasure (ShellSequence d)}

/-- The regular coefficient field with constant viscosity and continuous
skew part. -/
@[expose] noncomputable def skewRegCoeff (ν : ℝ) (k : C(Vec d, Mat d)) : RegCoeffField d where
  toFun := fun x => ν • (1 : Mat d) + k x
  entry_measurable i j :=
    (continuous_const.add ((continuous_apply j).comp ((continuous_apply i).comp k.continuous))).measurable
  entry_locInt i j :=
    (continuous_const.add ((continuous_apply j).comp ((continuous_apply i).comp k.continuous))).locallyIntegrable

theorem measurable_skewRegCoeff (ν : ℝ) : Measurable (skewRegCoeff (d := d) ν) := by
  have he (x : Vec d) (i j : Fin d) : Measurable (fun k : C(Vec d, Mat d) => k x i j) :=
    ((continuous_apply j).comp ((continuous_apply i).comp (continuous_eval_const (F := C(Vec d, Mat d)) x))).measurable
  refine measurable_into_regCoeffField' (fun x i j => measurable_const.add (he x i j)) ?_
  intro i j φ hφ
  have heval : Measurable (fun p : C(Vec d, Mat d) × Vec d => p.1 p.2 i j) := by
    have heval : Continuous (fun p : C(Vec d, Mat d) × Vec d => p.1 p.2) := continuous_eval
    exact ((continuous_apply j).comp ((continuous_apply i).comp heval)).measurable
  have hint : Measurable (fun p : C(Vec d, Mat d) × Vec d =>
      ((ν • (1 : Mat d)) i j + p.1 p.2 i j) * φ p.2) :=
    (measurable_const.add heval).mul (hφ.1.comp measurable_snd)
  exact hint.stronglyMeasurable.integral_prod_right'.measurable

/-- View the skew realizations as a random continuous function. -/
@[expose] def shellSkewContinuous {κ : ShellSequence d → Vec d → Mat d}
    (hκ : ∀ ω, Continuous (κ ω)) (ω : ShellSequence d) : C(Vec d, Mat d) :=
  ⟨κ ω, hκ ω⟩

theorem measurable_shellSkewContinuous
    {κ : ShellSequence d → Vec d → Mat d} {ρ : ℝ} (hκ : Blocks.IsStationarySkewField P κ ρ) :
    Measurable (shellSkewContinuous hκ.2.1) :=
  ContinuousMap.measurable_iff_eval.2 (fun x => (measurable_pi_apply x).comp hκ.1)

/-- The regular-field coefficient law used to form expectations of the
coarse blocks. -/
@[expose] noncomputable def shellSkewCoeffLaw
    (P : ProbabilityMeasure (ShellSequence d)) (ν : ℝ)
    {κ : ShellSequence d → Vec d → Mat d} {ρ : ℝ} (hκ : Blocks.IsStationarySkewField P κ ρ) :
    Ch04.RestrictionCoeffLaw d :=
  P.toMeasure.map (fun ω => skewRegCoeff ν (shellSkewContinuous hκ.2.1 ω))

theorem shellSkewCoeffLaw_stationary (hP : ShellLaw d gamma cstar P)
    (ν : ℝ) {κ : ShellSequence d → Vec d → Mat d} {ρ : ℝ}
    (hκ : Blocks.IsStationarySkewField P κ ρ) (x : Vec d) :
    Measure.map (translateReg x) (shellSkewCoeffLaw P ν hκ) = shellSkewCoeffLaw P ν hκ := by
  let f (ω : ShellSequence d) := skewRegCoeff ν (shellSkewContinuous hκ.2.1 ω)
  have hf : Measurable f := (measurable_skewRegCoeff ν).comp (measurable_shellSkewContinuous hκ)
  have he : translateReg x ∘ f = f ∘ ShellField.translateSequence x := by
    funext ω
    apply RegCoeffField.ext
    intro y
    change ν • (1 : Mat d) + κ ω (y + x) = ν • (1 : Mat d) + κ (ShellField.translateSequence x ω) y
    rw [hκ.2.2.2.1]
  change Measure.map (translateReg x) (Measure.map f P.toMeasure) = Measure.map f P.toMeasure
  have hx := Ergodic.shellLaw_measurePreserving_translate hP x
  rw [Measure.map_map (measurable_translateReg x) hf, he, ← Measure.map_map hf hx.measurable, hx.map_eq]

/-- Every sample is locally uniformly elliptic at positive viscosity. -/
theorem skewRegCoeff_locallyUniformlyElliptic (ν : ℝ) (hν : 0 < ν)
    (k : C(Vec d, Mat d)) (hk : ∀ x, (k x).transpose = -k x) :
    Ch04.AELocallyUniformlyEllipticField (skewRegCoeff ν k) := by
  intro Q
  let U := openCubeSet Q
  have hU := isOpenBoundedConvexDomain_openCubeSet Q
  have hcomp := hU.isBoundedDomain.isBounded.isCompact_closure
  obtain ⟨K, hK⟩ := hcomp.exists_bound_of_continuousOn k.continuous.continuousOn
  let Λ := ((d : ℝ) * (d : ℝ) * (ν + K) ^ 2 + ν ^ 2) / ν
  have hΛ : ν ≤ Λ := by
    apply (le_div_iff₀ hν).2
    have hh := mul_nonneg (mul_nonneg (Nat.cast_nonneg (α := ℝ) d) (Nat.cast_nonneg d))
      (sq_nonneg (ν + K))
    nlinarith only [hh]
  refine ⟨ν, Λ, hν, hΛ, hU.isOpen.measurableSet, ?_, ?_⟩
  · intro i j
    rw [show (fun x => restrictCoeffField U (skewRegCoeff ν k).toFun x i j) =
      U.indicator (fun x => skewRegCoeff ν k x i j) by
        funext x
        by_cases hx : x ∈ U <;> simp [restrictCoeffField, hx]]
    exact ((skewRegCoeff ν k).entry_measurable i j |>.indicator hU.isOpen.measurableSet).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem hU.isOpen.measurableSet] with x hx
    exact CoarseObservables.cutoff_ellipticMatrix ν hν K (k x) (hk x) (hK x (subset_closure hx))

/-- The probability law of the actual coefficient is a Chapter 4 law carrier. -/
theorem shellSkewCoeffLaw_carrier (ν : ℝ) (hν : 0 < ν)
    {κ : ShellSequence d → Vec d → Mat d} {ρ : ℝ} (hκ : Blocks.IsStationarySkewField P κ ρ) :
    Ch04.RestrictionLawCarrier (shellSkewCoeffLaw P ν hκ) := by
  let f (ω : ShellSequence d) := skewRegCoeff ν (shellSkewContinuous hκ.2.1 ω)
  have hf : Measurable f := (measurable_skewRegCoeff ν).comp (measurable_shellSkewContinuous hκ)
  refine ⟨(Measure.isProbabilityMeasure_map_iff hf.aemeasurable).2 inferInstance, ?_⟩
  change ∀ᵐ a ∂P.toMeasure.map f, Ch04.AELocallyUniformlyEllipticField a
  rw [ae_map_iff hf.aemeasurable measurableSet_aeLocallyUniformlyEllipticField]
  exact Eventually.of_forall fun ω =>
      skewRegCoeff_locallyUniformlyElliptic ν hν (shellSkewContinuous hκ.2.1 ω) (hκ.2.2.1 ω)

end SpontaneousStochasticity.Grad
