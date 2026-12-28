module

public import SpontaneousStochasticity.Sharp.Interfaces
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Analysis.SpecialFunctions.Gaussian.PoissonSummation
import Mathlib.Analysis.Calculus.Deriv.Polynomial

/-! # The spatial Gaussian weights as smooth functions and measures -/

public section

namespace SpontaneousStochasticity.Sharp.Flip

open Homogenization MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology

noncomputable section

variable {d : ℕ}

/-- The product Gaussian density with variance twice its time parameter. -/
@[expose] def density (s : ℝ) (x : Vec d) : ℝ :=
  ∏ i : Fin d, gaussianPDFReal 0 (2 * s.toNNReal) (x i)

/-- The product Gaussian density is nonnegative. -/
theorem density_nonneg (s : ℝ) (x : Vec d) : 0 ≤ density s x :=
  Finset.prod_nonneg fun _ _ => gaussianPDFReal_nonneg _ _ _

/-- The product Gaussian density is integrable over space. -/
theorem density_integrable (s : ℝ) : Integrable (density (d := d) s) :=
  Integrable.fintype_prod (fun _ => integrable_gaussianPDFReal 0 (2 * s.toNNReal))

/-- The probability law of independent centered Gaussian increments has the
product density with respect to Lebesgue measure. -/
theorem gaussian_product_density (s : ℝ) (hs : 0 < s) :
    Measure.pi (fun _ : Fin d => gaussianReal 0 (2 * s.toNNReal)) =
      (volume : Measure (Vec d)).withDensity (fun z => ENNReal.ofReal (density s z)) := by
  have hn : (2 * s.toNNReal : ℝ≥0) ≠ 0 := by
    exact mul_ne_zero (by norm_num) (Real.toNNReal_pos.2 hs).ne'
  refine Measure.pi_eq fun t ht => ?_
  have he (i : Fin d) : 0 ≤ ∫ x in t i, gaussianPDFReal 0 (2 * s.toNNReal) x :=
    integral_nonneg (fun _ => gaussianPDFReal_nonneg _ _ _)
  rw [withDensity_apply _ (MeasurableSet.univ_pi ht),
    ← ofReal_integral_eq_lintegral_ofReal (density_integrable s).restrict
      (ae_of_all _ (density_nonneg s))]
  change ENNReal.ofReal (∫ z, density s z
    ∂((Measure.pi fun _ : Fin d => (volume : Measure ℝ)).restrict _)) = _
  rw [Measure.restrict_pi_pi]
  unfold density
  rw [integral_fintype_prod_eq_prod, ENNReal.ofReal_prod_of_nonneg (fun i _ => he i)]
  exact Finset.prod_congr rfl fun i _ =>
    (gaussianReal_apply_eq_integral 0 hn (t i)).symm

/-- The spatial Gaussian weight has a real exponential expression. -/
theorem density_eq (s : ℝ) (hs : 0 < s) (x : Vec d) :
    density s x = (Real.sqrt (4 * Real.pi * s))⁻¹ ^ d *
      Real.exp (-(euclideanNorm x ^ 2) / (4 * s)) := by
  rw [euclideanNorm_sq, vecNormSq, vecDot, ← Finset.sum_neg_distrib]
  simp only [density, gaussianPDFReal, NNReal.coe_mul, NNReal.coe_ofNat,
    Real.coe_toNNReal _ hs.le, sub_zero, Finset.prod_mul_distrib,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← Real.exp_sum,
    ← Finset.sum_div, pow_two]
  congr 2 <;> ring_nf

/-- Integrating a measurable function against the increment law is equivalent
to integrating its product with the density. -/
theorem integral_density (s : ℝ) (hs : 0 < s) (f : Vec d → ℝ)
    :
    (∫ y, f y ∂Measure.pi (fun _ : Fin d => gaussianReal 0 (2 * s.toNNReal))) =
      ∫ y, density s y * f y := by
  have hm : Measurable (density (d := d) s) := by
    unfold density
    apply Finset.measurable_prod
    intro i _
    unfold gaussianPDFReal
    fun_prop
  rw [gaussian_product_density s hs]
  change (∫ y, f y ∂(volume : Measure (Vec d)).withDensity
    (fun z => ((density s z).toNNReal : ℝ≥0∞))) = _
  rw [integral_withDensity_eq_integral_smul hm.real_toNNReal]
  apply integral_congr_ae
  exact ae_of_all _ (fun y => by
    change ((density s y).toNNReal : ℝ) * f y = density s y * f y
    rw [Real.coe_toNNReal _ (density_nonneg _ _)])

end

end SpontaneousStochasticity.Sharp.Flip
