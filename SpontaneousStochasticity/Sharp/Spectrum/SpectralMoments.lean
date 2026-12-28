module

public import SpontaneousStochasticity.Sharp.Spectrum.DerivativeObservations
public import SpontaneousStochasticity.Sharp.Spectrum.Locality
import SpontaneousStochasticity.TranslationSpectral.CyclicRepresentation

/-! # Spectral moments and covariances of real observations -/

public section

namespace SpontaneousStochasticity.Sharp.Spectrum

open MeasureTheory ProbabilityTheory Homogenization TranslationSpectral
open Algsuperdiff.Frozen.Assumptions
open scoped ENNReal InnerProductSpace

noncomputable section

variable {d : ℕ} {γ cstar : ℝ} {P : ProbabilityMeasure (ShellSequence d)}

/-- Squared norms of complex L² classes are the integrated pointwise squares. -/
theorem norm_sq_lp_integral (g : Lp ℂ 2 P.toMeasure) :
    ‖g‖ ^ 2 = ∫ j, ‖g j‖ ^ 2 ∂P.toMeasure := by
  apply Complex.ofReal_injective
  have hg : (↑(‖g‖ ^ 2) : ℂ) = inner ℂ g g :=
    (Complex.ofReal_pow ‖g‖ 2).trans (inner_self_eq_norm_sq_to_K (𝕜 := ℂ) g).symm
  rw [hg, L2.inner_def, ← integral_complex_ofReal]
  exact integral_congr_ae (ae_of_all _ fun j =>
    (inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (g j)).trans (Complex.ofReal_pow ‖g j‖ 2).symm)

/-- In the real-valued observation case the characteristic function of its
spectral measure is the spatial covariance. -/
theorem charFun_real_observation (hP : ShellLaw d γ cstar P)
    (F : Lp ℂ 2 P.toMeasure) (f : ShellSequence d → ℝ)
    (hf : (F : ShellSequence d → ℂ) =ᵐ[P.toMeasure] fun j => (f j : ℂ))
    (x : EuclideanSpace ℝ (Fin d)) :
    charFun (shellSpectralMeasure hP F : Measure (EuclideanSpace ℝ (Fin d))) x =
      ((∫ j, f j * f (ShellField.translateSequence x.ofLp j) ∂P.toMeasure) : ℂ) := by
  rw [shellSpectralMeasure, charFun_unitaryCoefficientMeasure, L2.inner_def]
  apply integral_congr_ae
  have hT := ae_shellTranslation hP x.ofLp F
  filter_upwards [hf, hT, (Shell.measurePreserving_translate hP x.ofLp).quasiMeasurePreserving.ae_eq_comp hf]
    with j h₁ h₂ h₃
  change inner ℂ (F j) (shellTranslation hP x.ofLp F j) = _
  rw [h₁, h₂, Function.comp_apply, show F (ShellField.translateSequence x.ofLp j) = _ from h₃]
  simp [mul_comm]

/-- Every spectral square of a coordinate of the drift is integrable and
bounded by a constant depending only on the spatial dimension. -/
theorem spectral_drift_coordinate_moment (hP : ShellLaw d γ cstar P) (hd : 1 ≤ d)
    (l i : Fin d) :
    let μ : Measure (EuclideanSpace ℝ (Fin d)) := shellSpectralMeasure hP (driftL2 hP hd i)
    Integrable (fun ξ => (ξ l)^2) μ ∧ (∫ ξ, (ξ l)^2 ∂μ) ≤ ((d : ℝ) * 24)^2 := by
  intro μ
  obtain ⟨hm, he⟩ := drift_generator hP hd l i
  have hi := (memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable).mp hm
  have hnorm (ξ : EuclideanSpace ℝ (Fin d)) :
      ‖(ξ l : ℂ) * Complex.I‖ ^ 2 = (ξ l)^2 := by
    rw [norm_mul, Complex.norm_real, Complex.norm_I, mul_one, Real.norm_eq_abs, sq_abs]
  simp_rw [hnorm] at hi
  refine ⟨hi, ?_⟩
  have henergy := norm_sq_unitarySpectralApply (shellEuclideanTranslation hP)
    (shellEuclideanTranslation_zero hP) (shellEuclideanTranslation_add hP)
    (continuous_shellEuclideanTranslation hP) (driftL2 hP hd i) _ hm
  change ‖shellSpectralApply hP (driftL2 hP hd i) _ hm‖ ^ 2 = _ at henergy
  rw [← he] at henergy
  simp_rw [hnorm] at henergy
  change ‖driftDerivativeL2 hP hd l i‖ ^ 2 = ∫ ξ, (ξ l)^2 ∂μ at henergy
  rw [← henergy, norm_sq_lp_integral]
  obtain ⟨hI, hB⟩ := observable_moment hP (n := 2) (by norm_num)
  have hz : (0 : Vec d) ∈ openCubeSet (originCube d 0) := by
    simp [mem_openCubeSet_originCube_iff]
  calc
    _ ≤ ∫ j, (d : ℝ)^2 * ShellField.j2Observable d (j 0)^2 ∂P.toMeasure := by
      apply integral_mono_ae
        ((memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable _)).mp (Lp.memLp _))
        (hI.const_mul _)
      filter_upwards [ae_driftDerivativeL2 hP hd l i] with j hj
      rw [hj, ← mul_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) (driftDerivative_le_observable hd j hz l i) _
    _ ≤ _ := by
      rw [integral_const_mul, mul_pow]
      norm_num at hB ⊢
      exact mul_le_mul_of_nonneg_left hB (by positivity)

/-- The spectral second moment of the drift is uniformly bounded. -/
theorem spectral_drift_moment (hP : ShellLaw d γ cstar P) (hd : 1 ≤ d) (i : Fin d) :
    let μ : Measure (EuclideanSpace ℝ (Fin d)) := shellSpectralMeasure hP (driftL2 hP hd i)
    Integrable (fun ξ => ‖ξ‖^2) μ ∧ (∫ ξ, ‖ξ‖^2 ∂μ) ≤ (d : ℝ) * ((d : ℝ) * 24)^2 := by
  intro μ
  have h (l : Fin d) := spectral_drift_coordinate_moment hP hd l i
  simp only [EuclideanSpace.real_norm_sq_eq]
  refine ⟨integrable_finsetSum _ (fun l _ => (h l).1), ?_⟩
  rw [integral_finsetSum _ (fun l _ => (h l).1)]
  calc
    _ ≤ ∑ _ : Fin d, ((d : ℝ) * 24)^2 := Finset.sum_le_sum fun l _ => (h l).2
    _ = _ := by simp

end
end SpontaneousStochasticity.Sharp.Spectrum
