module

public import SpontaneousStochasticity.TranslationSpectral.CharacteristicLimit
public import Mathlib.Analysis.InnerProductSpace.LinearMap
import SpontaneousStochasticity.TranslationSpectral.SquareDensity
import SpontaneousStochasticity.TranslationSpectral.CoefficientWindow
import Mathlib.Analysis.SpecificLimits.Basic

/-! # Scalar measures of a strongly continuous unitary action

The diagonal coefficient of a unitary representation is the pointwise limit
of the Fourier transforms of the rescaled window energy measures. Tightness
and Fourier uniqueness give the corresponding finite positive measure.
-/

public section

namespace SpontaneousStochasticity.TranslationSpectral

open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology ComplexInnerProductSpace

variable {E H : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

omit [BorelSpace E] [FiniteDimensional ℝ E] in
private theorem charFun_shell_smul_measure (μ : Measure E) (c : ℝ≥0∞) (x : E) :
    charFun (c • μ) x = c.toReal • charFun μ x := by
  simp only [charFun_apply, integral_smul_measure]

variable (U : E → H ≃ₗᵢ[ℂ] H)

private noncomputable def windowApproximation (f : H)
    (hcont : Continuous fun x => U x f) (n : ℕ) : Measure E :=
  (fourierEnergyMeasure (coefficientWindowOrbit U f hcont ((n : ℝ) + 1))).map
    (fun ξ => ((n : ℝ) + 1)⁻¹ • ξ)

private instance (f : H) (hcont : Continuous fun x => U x f) (n : ℕ) :
    IsFiniteMeasure (windowApproximation U f hcont n) := by
  unfold windowApproximation
  exact Measure.isFiniteMeasure_map _ _

private theorem charFun_windowApproximation
    (hadd : ∀ x y v, U (x + y) v = U x (U y v)) (f : H)
    (hcont : Continuous fun x => U x f) (n : ℕ) (x : E) :
    charFun (windowApproximation U f hcont n) x =
      (coefficientWindowOverlap (((n : ℝ) + 1)⁻¹ • x) : ℂ) * ⟪f, U x f⟫ := by
  have hn : (n : ℝ) + 1 ≠ 0 := by positivity
  rw [windowApproximation, charFun_map_smul, charFun_fourierEnergyMeasure,
    inner_coefficientWindowOrbit_translate U hadd, smul_smul, mul_inv_cancel₀ hn, one_smul]

private theorem windowApproximation_univ
    (hzero : ∀ v, U 0 v = v) (hadd : ∀ x y v, U (x + y) v = U x (U y v)) (f : H)
    (hcont : Continuous fun x => U x f) (n : ℕ) :
    windowApproximation U f hcont n univ =
      ENNReal.ofReal (coefficientWindowOverlap (0 : E) * ‖f‖ ^ 2) := by
  have h := charFun_windowApproximation U hadd f hcont n (0 : E)
  rw [charFun_zero, smul_zero, hzero, inner_self_eq_norm_sq_to_K] at h
  have he : (windowApproximation U f hcont n).real univ =
      coefficientWindowOverlap (0 : E) * ‖f‖ ^ 2 := by
    apply Complex.ofReal_injective
    rw [Complex.ofReal_mul, Complex.ofReal_pow]
    exact h
  rw [← he, measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]

private theorem tendsto_windowOverlap (x : E) :
    Tendsto (fun n : ℕ => coefficientWindowOverlap (((n : ℝ) + 1)⁻¹ • x))
      atTop (𝓝 (coefficientWindowOverlap (0 : E))) := by
  have hn : Tendsto (fun n : ℕ => (n : ℝ) + 1) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  have hx := (tendsto_inv_atTop_zero.comp hn).smul (tendsto_const_nhds (x := x))
  exact (continuous_coefficientWindowOverlap.tendsto 0).comp
    (by simpa only [zero_smul, Function.comp_def] using hx)

private theorem exists_coefficient_measure_nonzero
    (hzero : ∀ v, U 0 v = v) (hadd : ∀ x y v, U (x + y) v = U x (U y v)) {f : H}
    (hf : f ≠ 0) (hcont : Continuous fun x => U x f) :
    ∃ μ : FiniteMeasure E, charFun (μ : Measure E) = fun x => ⟪f, U x f⟫ := by
  let c := coefficientWindowOverlap (0 : E)
  let a := c * ‖f‖ ^ 2
  have hc : 0 < c := coefficientWindowOverlap_zero_pos
  have ha : 0 < a := mul_pos hc (pow_pos (norm_pos_iff.mpr hf) _)
  let μ (n : ℕ) : ProbabilityMeasure E :=
    ⟨ENNReal.ofReal a⁻¹ • windowApproximation U f hcont n, ⟨by
      rw [Measure.smul_apply, windowApproximation_univ U hzero hadd]
      change ENNReal.ofReal a⁻¹ * ENNReal.ofReal a = 1
      rw [← ENNReal.ofReal_mul (inv_nonneg.mpr ha.le), inv_mul_cancel₀ ha.ne', ENNReal.ofReal_one]⟩⟩
  have hlim (x : E) : Tendsto (fun n => charFun (μ n : Measure E) x) atTop
      (𝓝 ((a⁻¹ : ℝ) • ((c : ℂ) * ⟪f, U x f⟫))) := by
    change Tendsto (fun n => charFun (ENNReal.ofReal a⁻¹ • windowApproximation U f hcont n) x)
      atTop _
    simp_rw [charFun_shell_smul_measure, ENNReal.toReal_ofReal (inv_nonneg.mpr ha.le),
      charFun_windowApproximation U hadd]
    exact ((Complex.continuous_ofReal.continuousAt.tendsto.comp
      (tendsto_windowOverlap x)).mul_const _).const_smul _
  have hνcont : Continuous (fun x => a⁻¹ • ((c : ℂ) * ⟪f, U x f⟫)) :=
    (Continuous.const_mul
      (show Continuous (fun x => ⟪f, U x f⟫) from continuous_const.inner hcont) (c : ℂ)).const_smul (a⁻¹ : ℝ)
  obtain ⟨ν, hν, _⟩ :=
    existsUnique_probabilityMeasure_charFun_of_tendsto μ hνcont.continuousAt hlim
  let b : ℝ≥0 := ⟨‖f‖ ^ 2, sq_nonneg _⟩
  refine ⟨b • ν.toFiniteMeasure, funext fun x => ?_⟩
  change charFun ((b : ℝ≥0∞) • (ν : Measure E)) x = ⟪f, U x f⟫
  rw [charFun_shell_smul_measure, hν, ENNReal.coe_toReal, ← mul_smul]
  rw [Complex.real_smul, ← mul_assoc, ← Complex.ofReal_mul]
  have he : (b : ℝ) * a⁻¹ * c = 1 := by
    change ‖f‖ ^ 2 * (c * ‖f‖ ^ 2)⁻¹ * c = 1
    field_simp [hc.ne', (norm_pos_iff.mpr hf).ne']
  rw [he, Complex.ofReal_one, one_mul]

/-- Every diagonal coefficient of a strongly continuous Euclidean unitary
representation is the characteristic function of a unique finite positive measure. -/
theorem existsUnique_unitaryCoefficientMeasure
    (hzero : ∀ v, U 0 v = v) (hadd : ∀ x y v, U (x + y) v = U x (U y v))
    (f : H) (hcont : Continuous fun x => U x f) :
    ∃! μ : FiniteMeasure E, charFun (μ : Measure E) = fun x => ⟪f, U x f⟫ := by
  have he : ∃ μ : FiniteMeasure E, charFun (μ : Measure E) = fun x => ⟪f, U x f⟫ := by
    by_cases hf : f = 0
    · refine ⟨0, ?_⟩
      subst f
      simp only [FiniteMeasure.toMeasure_zero, funext_iff, charFun_zero_measure, inner_zero_left,
        implies_true]
    · exact exists_coefficient_measure_nonzero U hzero hadd hf hcont
  obtain ⟨μ, hμ⟩ := he
  refine ⟨μ, hμ, fun ν hν => FiniteMeasure.toMeasure_injective (Measure.ext_of_charFun ?_)⟩
  rw [hν, hμ]

end SpontaneousStochasticity.TranslationSpectral
