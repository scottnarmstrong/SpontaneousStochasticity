module

public import SpontaneousStochasticity.Sharp.Interfaces
import SpontaneousStochasticity.Sharp.Heat.Product
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! # Product densities for positive heat times -/

public section

namespace SpontaneousStochasticity.Sharp.Heat

open Homogenization MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal

noncomputable section

variable {d : ℕ}

/-- The density of the independent Gaussian coordinates with a common variance. -/
@[expose] def productDensity (v : ℝ≥0) (x y : Vec d) : ℝ :=
  ∏ i : Fin d, gaussianPDFReal (x i) v (y i)

/-- Gaussian product densities are nonnegative. -/
theorem productDensity_nonneg (v : ℝ≥0) (x y : Vec d) : 0 ≤ productDensity v x y := by
  exact Finset.prod_nonneg fun i _ => gaussianPDFReal_nonneg _ _ _

/-- Gaussian product densities are integrable. -/
theorem productDensity_integrable (v : ℝ≥0) (x : Vec d) :
    Integrable (productDensity v x) volume := by
  exact Integrable.fintype_prod_dep (fun i => integrable_gaussianPDFReal (x i) v)

/-- The independent Gaussian law has the product of its scalar densities. -/
theorem gaussian_pi_withDensity (v : ℝ≥0) (hv : v ≠ 0) (x : Vec d) :
    Measure.pi (fun i : Fin d => gaussianReal (x i) v) =
      volume.withDensity (fun y => ENNReal.ofReal (productDensity v x y)) := by
  apply Measure.pi_eq
  intro s hs
  rw [withDensity_apply _ (MeasurableSet.univ_pi hs)]
  rw [← ofReal_integral_eq_lintegral_ofReal (productDensity_integrable v x).restrict
    (ae_of_all _ (productDensity_nonneg v x))]
  change ENNReal.ofReal (∫ y in Set.univ.pi s, ∏ i : Fin d,
    gaussianPDFReal (x i) v (y i) ∂Measure.pi (fun _ => volume)) = _
  rw [Measure.restrict_pi_pi, integral_fintype_prod_eq_prod,
    ENNReal.ofReal_prod_of_nonneg]
  · simp_rw [gaussianReal_apply_eq_integral _ hv]
  · intro i _
    exact integral_nonneg (gaussianPDFReal_nonneg _ _)

/-- The heat average can be integrated against the translated Gaussian density. -/
theorem heat_eq_density (s : ℝ) (hs : 0 < s) (f : Vec d → ℝ) (hf : Measurable f)
    (x : Vec d) : heat s f x = ∫ y, productDensity (2 * s.toNNReal) x y * f y := by
  have hv : (2 * s.toNNReal : ℝ≥0) ≠ 0 := by positivity
  rw [heat_eq_kernel s f hf, Brown.brownianHeatSemigroup_apply]
  have hrate : Brown.brownianVarianceRate ⟨1, by norm_num⟩ = 2 := by
    apply Subtype.ext
    norm_num [Brown.brownianVarianceRate]
  rw [hrate, gaussian_pi_withDensity _ hv]
  rw [integral_withDensity_eq_integral_toReal_smul]
  · congr 1
    funext y
    rw [ENNReal.toReal_ofReal (productDensity_nonneg _ _ _), smul_eq_mul]
  · unfold productDensity
    exact (Finset.measurable_prod _ fun i _ =>
      (measurable_gaussianPDFReal _ _).comp (measurable_pi_apply i)).ennreal_ofReal
  · exact ae_of_all _ fun _ => ENNReal.ofReal_lt_top

end
end SpontaneousStochasticity.Sharp.Heat
