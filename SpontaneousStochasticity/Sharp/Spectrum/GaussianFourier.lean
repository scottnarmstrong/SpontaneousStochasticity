module

public import SpontaneousStochasticity.Sharp.Spectrum.SpectralMoments
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic

/-! # Characteristic functions of the product heat law -/

public section

namespace SpontaneousStochasticity.Sharp.Spectrum

open MeasureTheory ProbabilityTheory Homogenization BoundedContinuousFunction
open scoped ENNReal NNReal InnerProductSpace

noncomputable section

variable {d : ℕ}

/-- The heat law with coordinate variance twice the time. -/
@[expose] def heatLaw (d : ℕ) (s : ℝ≥0) : Measure (Vec d) :=
  Measure.pi (fun _ : Fin d => gaussianReal 0 (2*s))

instance (s : ℝ≥0) : IsProbabilityMeasure (heatLaw d s) := by
  unfold heatLaw
  infer_instance

/-- The characteristic function of the heat law is the Gaussian frequency cutoff. -/
theorem heatLaw_character (s : ℝ≥0) (ξ : EuclideanSpace ℝ (Fin d)) :
    (∫ x, innerProbChar ξ (HilbertVec.ofVec x) ∂heatLaw d s) =
      (Real.exp (-(s : ℝ) * ‖ξ‖^2) : ℂ) := by
  have hh : Continuous (HilbertVec.ofVec : Vec d → HilbertVec d) := PiLp.continuous_toLp 2 _
  rw [← integral_map hh.measurable.aemeasurable
      (innerProbChar ξ).continuous.aestronglyMeasurable,
    ← charFun_eq_integral_innerProbChar]
  unfold heatLaw
  rw [charFun_pi]
  simp_rw [charFun_gaussianReal, ← Complex.exp_sum]
  rw [Complex.ofReal_exp]
  congr 1
  simp only [Complex.ofReal_zero, mul_zero, zero_mul, zero_sub, NNReal.coe_mul,
    NNReal.coe_ofNat, EuclideanSpace.real_norm_sq_eq, Complex.ofReal_mul,
    Complex.ofReal_neg, Complex.ofReal_sum, Complex.ofReal_pow]
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by norm_num; ring

/-- A Gaussian cutoff paired with any finite measure is an average of its
characteristic function against the product heat law. -/
theorem integral_heat_cutoff (s : ℝ≥0) (μ : Measure (EuclideanSpace ℝ (Fin d)))
    [IsFiniteMeasure μ] :
    (∫ ξ, Real.exp (-(s : ℝ) * ‖ξ‖^2) ∂μ : ℝ) =
      (∫ x, charFun μ (HilbertVec.ofVec x) ∂heatLaw d s).re := by
  have hcont : Continuous (fun p : EuclideanSpace ℝ (Fin d) × Vec d =>
    innerProbChar p.1 (HilbertVec.ofVec p.2)) := by
    simp only [innerProbChar_apply]
    have hh : Continuous (fun p : EuclideanSpace ℝ (Fin d) × Vec d =>
        HilbertVec.ofVec p.2) := (PiLp.continuous_toLp 2 _).comp continuous_snd
    exact Complex.continuous_exp.comp
      ((Complex.continuous_ofReal.comp (hh.inner continuous_fst)).mul continuous_const)
  have hi : Integrable (fun p : EuclideanSpace ℝ (Fin d) × Vec d =>
    innerProbChar p.1 (HilbertVec.ofVec p.2)) (μ.prod (heatLaw d s)) :=
    (integrable_const (1 : ℝ)).mono' hcont.aestronglyMeasurable
      (ae_of_all _ fun p => by rw [innerProbChar_apply, Complex.norm_exp_ofReal_mul_I])
  have he (ξ : EuclideanSpace ℝ (Fin d)) (x : Vec d) :
      innerProbChar ξ (HilbertVec.ofVec x) = innerProbChar (HilbertVec.ofVec x) ξ := by
    simp only [innerProbChar_apply, real_inner_comm]
  have h := (integral_prod _ hi).symm.trans (integral_prod_symm _ hi)
  simp_rw [heatLaw_character] at h
  have hr (x : Vec d) :
      (∫ ξ, innerProbChar ξ (HilbertVec.ofVec x) ∂μ) =
        charFun μ (HilbertVec.ofVec x) := by
    rw [charFun_eq_integral_innerProbChar]
    exact integral_congr_ae (ae_of_all _ fun ξ => he ξ x)
  simp_rw [hr] at h
  rw [integral_complex_ofReal] at h
  exact congrArg Complex.re h

end
end SpontaneousStochasticity.Sharp.Spectrum
