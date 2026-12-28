module

public import SpontaneousStochasticity.Endpoint.DistributionMollifier
public import Mathlib.Analysis.Fourier.Convolution
import SpontaneousStochasticity.Endpoint.KernelScale

/-! # Mollification and its adjoint on smooth compact tests -/

public section

namespace SpontaneousStochasticity.Domain

open Endpoint Function FourierTransform LineDeriv MeasureTheory Set
open scoped ENNReal Convolution SchwartzMap

variable {d : ℕ}

/-- The transpose of the dyadic smoothing on real scalar tests. -/
@[expose] noncomputable def domain_adjoint_dyadic_smooth (n : ℕ) (f : (EuclideanSpace ℝ (Fin d)) → ℝ) (x : (EuclideanSpace ℝ (Fin d))) : ℝ :=
  ∫ y, dyadicMollifier n (y - x) * f y

/-- Smoothing commutes with the real part inclusion. -/
theorem domain_ofReal_dyadic_smooth (n : ℕ) (f : (EuclideanSpace ℝ (Fin d)) → ℝ) (x : (EuclideanSpace ℝ (Fin d))) :
    dyadicSmooth n (fun y => Complex.ofReal (f y)) x = Complex.ofReal (dyadicSmooth n f x) := by
  simp only [dyadicSmooth, convolution_lsmul, smul_eq_mul, Complex.real_smul,
    ← Complex.ofReal_mul, integral_complex_ofReal]

/-- The reflected mollifier on Schwartz tests agrees with the transpose
of the scalar smoothing. -/
theorem domain_schwartz_conv_adjoint (n : ℕ) (φ : 𝓢((EuclideanSpace ℝ (Fin d)), ℂ)) (f : (EuclideanSpace ℝ (Fin d)) → ℝ)
    (hφ : ∀ x, φ x = Complex.ofReal (f x)) (x : (EuclideanSpace ℝ (Fin d))) :
    SchwartzMap.convolution (ContinuousLinearMap.lsmul ℂ ℂ (E := ℂ)) (dyadicMollifierTest n 0) φ x =
      Complex.ofReal (domain_adjoint_dyadic_smooth n f x) := by
  rw [SchwartzMap.convolution_apply, convolution_lsmul_swap,
    domain_adjoint_dyadic_smooth, ← integral_complex_ofReal]
  apply integral_congr_ae
  refine .of_forall fun y => ?_
  change dyadicMollifierTest n 0 (x - y) • φ y = Complex.ofReal (dyadicMollifier n (y - x) * f y)
  rw [dyadicMollifierTest_apply, zero_sub, neg_sub, hφ y, smul_eq_mul, Complex.ofReal_mul]

/-- The adjoint smoothing stays inside the same closed thickening of
the test support as the original smoothing. -/
theorem domain_adjoint_smooth_tsupport_subset (n : ℕ) {f : (EuclideanSpace ℝ (Fin d)) → ℝ}
    {K : Set (EuclideanSpace ℝ (Fin d))} (hf : support f ⊆ K) :
    tsupport (domain_adjoint_dyadic_smooth n f) ⊆ Metric.cthickening ((2 : ℝ)⁻¹ ^ n) K := by
  apply closure_minimal _ Metric.isClosed_cthickening
  intro x hx
  by_contra h
  have he : domain_adjoint_dyadic_smooth n f x = 0 := by
    rw [domain_adjoint_dyadic_smooth]
    apply integral_eq_zero_of_ae
    refine .of_forall fun y => ?_
    change dyadicMollifier n (y - x) * f y = 0
    by_cases hy : y ∈ K
    · have hdist : (2 : ℝ)⁻¹ ^ n ≤ ‖y - x‖ := by
        by_contra! hlt
        exact h (Metric.thickening_subset_cthickening _ _ (Metric.ball_subset_thickening hy _
          (by simpa only [Metric.mem_ball, dist_eq_norm, norm_sub_rev x y] using hlt)))
      rw [dyadicMollifier_eq_zero n hdist, zero_mul]
    · rw [notMem_support.mp (fun H => hy (hf H)), mul_zero]
  exact hx he

/-- Directional differentiation commutes with the Schwartz convolution
used to transfer the mollifier onto a test. -/
theorem domain_schwartz_conv_deriv (n : ℕ) (φ : 𝓢((EuclideanSpace ℝ (Fin d)), ℂ)) (m : (EuclideanSpace ℝ (Fin d))) :
    lineDerivOp m (SchwartzMap.convolution (ContinuousLinearMap.lsmul ℂ ℂ (E := ℂ)) (dyadicMollifierTest n 0) φ) =
      SchwartzMap.convolution (ContinuousLinearMap.lsmul ℂ ℂ (E := ℂ)) (dyadicMollifierTest n 0) (lineDerivOp m φ) := by
  apply (fourierEquiv ℂ 𝓢((EuclideanSpace ℝ (Fin d)), ℂ)).injective
  change 𝓕 (lineDerivOp m (SchwartzMap.convolution (ContinuousLinearMap.lsmul ℂ ℂ (E := ℂ)) (dyadicMollifierTest n 0) φ)) =
    𝓕 (SchwartzMap.convolution (ContinuousLinearMap.lsmul ℂ ℂ (E := ℂ)) (dyadicMollifierTest n 0) (lineDerivOp m φ))
  rw [SchwartzMap.fourier_lineDerivOp_eq, SchwartzMap.fourier_convolution,
    SchwartzMap.fourier_convolution, SchwartzMap.fourier_lineDerivOp_eq]
  ext x
  simp only [smul_apply, SchwartzMap.smulLeftCLM_apply_apply (by fun_prop :
    (fun x : (EuclideanSpace ℝ (Fin d)) => inner ℝ x m).HasTemperateGrowth), SchwartzMap.pairing_apply_apply, ContinuousLinearMap.lsmul_apply, Complex.real_smul, smul_eq_mul]
  ring

end SpontaneousStochasticity.Domain
