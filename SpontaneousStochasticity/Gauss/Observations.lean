module

public import SpontaneousStochasticity.Statements.Defs.RescaledTimeLaw
public import SpontaneousStochasticity.Statements.Defs.OpenCube
public import MarkovProcess.Killed.GluingPotential
public import MarkovProcess.Lifetime.ExitTime
public import SpontaneousStochasticity.Viscous.Exist.Occupation
import Mathlib.MeasureTheory.Integral.BoundedContinuousFunction

/-! # The fixed and killed observation functionals -/

public section

namespace SpontaneousStochasticity.Gauss

open DivergenceFormProcess.Form Homogenization MarkovProcess MeasureTheory Set Viscous
open scoped BoundedContinuousFunction ENNReal NNReal

/-- Strict survival up to the sampled observation time. -/
@[expose] def gaussianClockSurvival {d : ℕ} (Q : Set (Vec d)) :
    Set (ℝ≥0 × ContinuousPath (Vec d)) :=
  {p | (p.1 : ℝ≥0∞) < ContinuousPath.exitTime Q p.2}

theorem measurableSet_gaussianClockSurvival {d : ℕ} {Q : Set (Vec d)} (hQ : IsOpen Q) :
    MeasurableSet (gaussianClockSurvival Q) :=
  measurableSet_lt (measurable_coe_nnreal_ennreal.comp measurable_fst)
    ((ContinuousPath.measurable_exitTime Q hQ).comp measurable_snd)

/-- The normalized fixed-time test on path space. -/
theorem gaussian_integral_rescaledTimeLaw {d : ℕ} {gamma cstar : ℝ}
    (hg : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32) (hcstar : 0 < cstar)
    (t : ℝ≥0) (ht : 0 < t) (L : PathLaw d) (g : Vec d →ᵇ ℝ) :
    let R := inviscidSpreadingLength hg hcstar t
    (∫ x, g x ∂(rescaledTimeLaw hg hcstar t ht L).toMeasure) =
      ∫ w, g (R⁻¹ • w t) ∂L.toMeasure := by
  intro R
  apply integral_map
  · exact ((ContinuousPath.continuous_eval t).const_smul R⁻¹).measurable.aemeasurable
  · exact g.continuous.aestronglyMeasurable

/-- Restriction of the normalized global test to the comparison cube. -/
@[expose] noncomputable def gaussianCubeTest {d : ℕ} (z : Vec d) (r R : ℝ)
    (g : Vec d →ᵇ ℝ) : openCube z r →ᵇ ℝ :=
  g.compContinuous ⟨fun x => R⁻¹ • x.1, continuous_subtype_val.const_smul R⁻¹⟩

theorem gaussianCubeTest_norm_le {d : ℕ} (z : Vec d) (r R : ℝ) (g : Vec d →ᵇ ℝ) :
    ‖gaussianCubeTest z r R g‖ ≤ ‖g‖ :=
  (BoundedContinuousFunction.norm_le (norm_nonneg g)).2 fun x => g.norm_coe_le_norm (R⁻¹ • x.1)

/-- On survival the normalized global test and its extension from the cube
give the same killed observation. -/
theorem gaussian_clock_indicator_cubeTest {d : ℕ} (z : Vec d) (r R : ℝ)
    (g : Vec d →ᵇ ℝ) (p : ℝ≥0 × ContinuousPath (Vec d)) :
    let Q := openCube z r
    (gaussianClockSurvival Q).indicator (fun p => g (R⁻¹ • p.2 p.1)) p =
      (gaussianClockSurvival Q).indicator
        (fun p => extendCubeDatum Q (gaussianCubeTest z r R g) (p.2 p.1)) p := by
  intro Q
  by_cases hp : p ∈ gaussianClockSurvival Q
  · rw [indicator_of_mem hp, indicator_of_mem hp]
    exact (domainExtension_of_mem (f := gaussianCubeTest z r R g)
      (ContinuousPath.mem_of_lt_exitTime Q p.2 p.1 hp)).symm
  · rw [indicator_of_notMem hp, indicator_of_notMem hp]

theorem gaussian_path_test_integrable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (mu : Measure Ω) [IsFiniteMeasure mu] {F : Ω → Vec d} (hF : Measurable F) (g : Vec d →ᵇ ℝ) :
    Integrable (fun x => g (F x)) mu :=
  Integrable.of_bound (g.continuous.measurable.comp hF).aestronglyMeasurable
    ‖g‖ (Filter.Eventually.of_forall fun x => g.norm_coe_le_norm (F x))

/-- If two tests differ by at most `delta` off an exceptional event and by
at most `b` on it, their integrals differ by at most `delta + b * μ(E)`. -/
theorem gaussian_integral_sub_le_exception {Ω : Type*} [MeasurableSpace Ω]
    (mu : Measure Ω) [IsProbabilityMeasure mu] {F G : Ω → ℝ}
    (hF : Integrable F mu) (hG : Integrable G mu)
    {E : Set Ω} (hE : MeasurableSet E) {delta b : ℝ} (hd : 0 ≤ delta) (_hb : 0 ≤ b)
    (hgood : ∀ x ∉ E, |F x - G x| ≤ delta) (hbad : ∀ x ∈ E, |F x - G x| ≤ b) :
    |(∫ x, F x ∂mu) - (∫ x, G x ∂mu)| ≤ delta + b * (mu E).toReal := by
  have hI : Integrable (E.indicator (fun _ => b)) mu := (integrable_const b).indicator hE
  rw [← integral_sub hF hG]
  refine abs_integral_le_integral_abs.trans ?_
  calc
    _ ≤ ∫ x, delta + E.indicator (fun _ => b) x ∂mu := by
      apply integral_mono (hF.sub hG).abs ((integrable_const delta).add hI)
      intro x
      change |F x - G x| ≤ delta + E.indicator (fun _ => b) x
      by_cases hx : x ∈ E
      · rw [indicator_of_mem hx]
        exact (hbad x hx).trans (le_add_of_nonneg_left hd)
      · rw [indicator_of_notMem hx, add_zero]
        exact hgood x hx
    _ = _ := by
      rw [integral_add (integrable_const delta) hI, integral_const, integral_indicator hE,
        setIntegral_const, probReal_univ, smul_eq_mul, one_mul, smul_eq_mul, Measure.real,
        mul_comm (mu E).toReal b]

end SpontaneousStochasticity.Gauss
