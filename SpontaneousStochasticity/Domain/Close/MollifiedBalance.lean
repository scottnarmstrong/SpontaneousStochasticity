module

public import Homogenization.Ambient.BlockMatrix
public import Mathlib.Analysis.Distribution.Sobolev
public import Mathlib.Analysis.Fourier.Convolution
public import SpontaneousStochasticity.Endpoint.DistributionMollifier
import SpontaneousStochasticity.Domain.Close.DistributionPairing
import SpontaneousStochasticity.Domain.Close.MollifiedTests

/-! # The exact mollified cutoff energy balance -/

public section

namespace SpontaneousStochasticity.Domain

open Endpoint Filter Function Homogenization LineDeriv MeasureTheory Set TemperedDistribution
open scoped ENNReal Convolution SchwartzMap

variable {d : ℕ}

/-- The real part of a distributional pairing with a smoothed real test
is the integral of the real parts of the mollified density. -/
theorem domain_mollified_dist_real_pairing {θ : ℝ} (n : ℕ) {J : 𝓢'(EuclideanSpace ℝ (Fin d), ℂ)} {b : (Lp (α := EuclideanSpace ℝ (Fin d)) ℂ 2 volume)}
    (hJ : besselPotential _ ℂ (-θ) J = Lp.toTemperedDistributionCLM ℂ volume 2 b) (φ : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) (f : (EuclideanSpace ℝ (Fin d)) → ℝ)
    (hφ : ∀ x, φ x = Complex.ofReal (f x)) :
    Integrable (fun x => f x * (dyadicSmoothDistribution n J x).re) volume ∧
      (∫ x, f x * (dyadicSmoothDistribution n J x).re) = (J ((SchwartzMap.convolution (ContinuousLinearMap.lsmul ℂ ℂ (E := ℂ)) (dyadicMollifierTest n 0)) φ)).re := by
  obtain ⟨hI, he⟩ := domain_mollified_dist_pairing n J b hJ φ
  have hh (x : (EuclideanSpace ℝ (Fin d))) : (φ x * dyadicSmoothDistribution n J x).re =
      f x * (dyadicSmoothDistribution n J x).re := by
    rw [hφ, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  have hRe := integral_re hI
  change (∫ x, (φ x * dyadicSmoothDistribution n J x).re) =
    (∫ x, φ x * dyadicSmoothDistribution n J x).re at hRe
  rw [he] at hRe
  simp only [hh] at hRe
  refine ⟨?_, hRe⟩
  have h := Complex.reCLM.integrable_comp hI
  change Integrable (fun x => (φ x * dyadicSmoothDistribution n J x).re) volume at h
  simpa only [hh] using h

private theorem domain_compact_schwartz_real_deriv {f : (EuclideanSpace ℝ (Fin d)) → ℝ}
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hfc : HasCompactSupport f) (x m : (EuclideanSpace ℝ (Fin d))) :
    let φ := (hfc.comp_left Complex.ofReal_zero).toSchwartzMap (Complex.ofRealCLM.contDiff.comp hf)
    (lineDerivOp m φ : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) x = Complex.ofReal (fderiv ℝ f x m) := by
  intro φ
  rw [SchwartzMap.lineDerivOp_apply_eq_fderiv]
  have H := Complex.ofRealCLM.hasFDerivAt.comp x ((hf.differentiable (by simp) x).hasFDerivAt)
  change fderiv ℝ (Complex.ofRealCLM ∘ f) x m = _
  rw [H.fderiv]
  rfl

/-- Test the mollified local divergence equation with the compact product
of the cutoff and the mollified potential. Antisymmetry removes the
diagonal of the stream, leaving the commutator and the cutoff cross term. -/
theorem domain_mollified_energy_balance {θ : ℝ} (n : ℕ) (κ : (EuclideanSpace ℝ (Fin d)) → Mat d)
    (hκ : ∀ x, matTranspose (κ x) = -κ x)
    (χ U g : (EuclideanSpace ℝ (Fin d)) → ℝ) (hχ : ContDiff ℝ (⊤ : ℕ∞) χ) (hχc : HasCompactSupport χ)
    (hU : ContDiff ℝ (⊤ : ℕ∞) U)
    (J : Fin d → 𝓢'(EuclideanSpace ℝ (Fin d), ℂ)) (Z : Fin d → (Lp (α := EuclideanSpace ℝ (Fin d)) ℂ 2 volume)) (hJ : ∀ i, besselPotential _ ℂ (-θ) (J i) = Lp.toTemperedDistributionCLM ℂ volume 2 (Z i))
    (v : (Lp (α := EuclideanSpace ℝ (Fin d)) ℂ 2 volume)) (hv : (v : (EuclideanSpace ℝ (Fin d)) → ℂ) =ᵐ[volume] fun x => Complex.ofReal (g x))
    (O : Set (EuclideanSpace ℝ (Fin d)))
    (hdiv : ∀ (f : (EuclideanSpace ℝ (Fin d)) → ℝ) (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hfc : HasCompactSupport f),
      tsupport f ⊆ O →
        let φ := (hfc.comp_left Complex.ofReal_zero).toSchwartzMap (Complex.ofRealCLM.contDiff.comp hf)
        (∑ i, J i (lineDerivOp (EuclideanSpace.single (𝕜 := ℝ) i 1) φ)).re = -(∫ x, g x * f x))
    (hO : Metric.cthickening ((2 : ℝ)⁻¹ ^ n) (tsupport χ) ⊆ O) :
    let D (x : (EuclideanSpace ℝ (Fin d))) (i : Fin d) := fderiv ℝ U x (EuclideanSpace.single (𝕜 := ℝ) i 1)
    let S (x : (EuclideanSpace ℝ (Fin d))) (i : Fin d) := (dyadicSmoothDistribution n (J i) x).re
    (∫ x, χ x * vecDot (S x - matVecMul (κ x) (D x)) (D x)) =
      -(∫ x, χ x * U x * dyadicSmooth n g x) -
        ∫ x, vecDot (S x) (fun i => U x * fderiv ℝ χ x (EuclideanSpace.single (𝕜 := ℝ) i 1)) := by
  intro D S
  let f (x : (EuclideanSpace ℝ (Fin d))) := χ x * U x
  have hf : ContDiff ℝ (⊤ : ℕ∞) f := hχ.mul hU
  have hfc : HasCompactSupport f := hχc.mul_right
  let φ : 𝓢(EuclideanSpace ℝ (Fin d), ℂ) :=
    (hfc.comp_left Complex.ofReal_zero).toSchwartzMap (Complex.ofRealCLM.contDiff.comp hf)
  let A (i : Fin d) (x : (EuclideanSpace ℝ (Fin d))) := χ x * D x i
  let T (i : Fin d) (x : (EuclideanSpace ℝ (Fin d))) := U x * fderiv ℝ χ x (EuclideanSpace.single (𝕜 := ℝ) i 1)
  have hcA (i : Fin d) : ContDiff ℝ (⊤ : ℕ∞) (A i) :=
    hχ.mul ((hU.fderiv_right (by simp)).clm_apply contDiff_const)
  have hcT (i : Fin d) : ContDiff ℝ (⊤ : ℕ∞) (T i) :=
    hU.mul ((hχ.fderiv_right (by simp)).clm_apply contDiff_const)
  have hAc (i : Fin d) : HasCompactSupport (A i) := hχc.mul_right
  have hTc (i : Fin d) : HasCompactSupport (T i) :=
    (hχc.fderiv_apply ℝ (EuclideanSpace.single (𝕜 := ℝ) i 1)).mul_left
  let sch (p : (EuclideanSpace ℝ (Fin d)) → ℝ) (hp : ContDiff ℝ (⊤ : ℕ∞) p) (hpc : HasCompactSupport p) : 𝓢(EuclideanSpace ℝ (Fin d), ℂ) :=
    (hpc.comp_left Complex.ofReal_zero).toSchwartzMap (Complex.ofRealCLM.contDiff.comp hp)
  have hAi (i : Fin d) := (domain_mollified_dist_real_pairing n (hJ i)
    (sch (A i) (hcA i) (hAc i)) (A i) (fun _ => rfl)).1
  have hTi (i : Fin d) := (domain_mollified_dist_real_pairing n (hJ i)
    (sch (T i) (hcT i) (hTc i)) (T i) (fun _ => rfl)).1
  have hfd (i : Fin d) (x : (EuclideanSpace ℝ (Fin d))) : fderiv ℝ f x (EuclideanSpace.single (𝕜 := ℝ) i 1) = A i x + T i x := by
    change fderiv ℝ (χ * U) x (EuclideanSpace.single (𝕜 := ℝ) i 1) = _
    dsimp only [A, T, D]
    rw [fderiv_mul (hχ.differentiable (by simp) x) (hU.differentiable (by simp) x),
      add_apply, smul_apply, smul_apply,
      smul_eq_mul, smul_eq_mul, add_comm]
  have hsupp : support f ⊆ tsupport χ :=
    (support_mul_subset_left χ U).trans subset_closure
  let f' := domain_adjoint_dyadic_smooth n f
  have hf' (x : (EuclideanSpace ℝ (Fin d))) : (SchwartzMap.convolution (ContinuousLinearMap.lsmul ℂ ℂ (E := ℂ)) (dyadicMollifierTest n 0)) φ x = Complex.ofReal (f' x) :=
    domain_schwartz_conv_adjoint n φ f (fun _ => rfl) x
  have hf'S : ContDiff ℝ (⊤ : ℕ∞) f' := by
    have H := Complex.reCLM.contDiff.comp (((SchwartzMap.convolution (ContinuousLinearMap.lsmul ℂ ℂ (E := ℂ)) (dyadicMollifierTest n 0)) φ).smooth ⊤)
    have eq : Complex.reCLM ∘ (⇑((SchwartzMap.convolution (ContinuousLinearMap.lsmul ℂ ℂ (E := ℂ)) (dyadicMollifierTest n 0)) φ)) = f' :=
      funext fun x => by change ((SchwartzMap.convolution (ContinuousLinearMap.lsmul ℂ ℂ (E := ℂ)) (dyadicMollifierTest n 0)) φ x).re = _; rw [hf', Complex.ofReal_re]
    rwa [eq] at H
  have hf'supp := domain_adjoint_smooth_tsupport_subset n hsupp
  have hf'C : HasCompactSupport f' :=
    hχc.isCompact.cthickening.of_isClosed_subset (isClosed_tsupport f') hf'supp
  have heC : sch f' hf'S hf'C = (SchwartzMap.convolution (ContinuousLinearMap.lsmul ℂ ℂ (E := ℂ)) (dyadicMollifierTest n 0)) φ := by
    ext x
    exact (hf' x).symm
  have H := hdiv f' hf'S hf'C (hf'supp.trans hO)
  change (∑ i, J i (lineDerivOp (EuclideanSpace.single (𝕜 := ℝ) i 1) (sch f' hf'S hf'C))).re = -∫ x, g x * f' x at H
  rw [heC] at H
  simp only [domain_schwartz_conv_deriv] at H
  have hbal (i : Fin d) :
      (J i ((SchwartzMap.convolution (ContinuousLinearMap.lsmul ℂ ℂ (E := ℂ)) (dyadicMollifierTest n 0)) (lineDerivOp (EuclideanSpace.single (𝕜 := ℝ) i 1) φ))).re =
        (∫ x, A i x * S x i) + (∫ x, T i x * S x i) := by
    rw [← (domain_mollified_dist_real_pairing n (hJ i) (lineDerivOp (EuclideanSpace.single (𝕜 := ℝ) i 1) φ)
      (fun x => fderiv ℝ f x (EuclideanSpace.single (𝕜 := ℝ) i 1)) (fun x => domain_compact_schwartz_real_deriv hf hfc x (EuclideanSpace.single (𝕜 := ℝ) i 1))).2]
    simp_rw [hfd, add_mul]
    exact integral_add (hAi i) (hTi i)
  have hgv : besselPotential _ ℂ (-0) (Lp.toTemperedDistributionCLM ℂ volume 2 v) = Lp.toTemperedDistributionCLM ℂ volume 2 v := by rw [neg_zero, besselPotential_zero, ContinuousLinearMap.id_apply]
  have hgS (x : (EuclideanSpace ℝ (Fin d))) : dyadicSmoothDistribution n (Lp.toTemperedDistributionCLM ℂ volume 2 v) x = Complex.ofReal (dyadicSmooth n g x) := by
    rw [Lp.toTemperedDistributionCLM_apply, dyadicSmoothDistribution_toTemperedDistribution, ← domain_ofReal_dyadic_smooth]
    exact congrFun (convolution_congr _ EventuallyEq.rfl hv) x
  have hsrc := (domain_mollified_dist_real_pairing n hgv φ f (fun _ => rfl)).2
  simp only [hgS, Complex.ofReal_re] at hsrc
  have hright : ((Lp.toTemperedDistributionCLM ℂ volume 2 v) ((SchwartzMap.convolution (ContinuousLinearMap.lsmul ℂ ℂ (E := ℂ)) (dyadicMollifierTest n 0)) φ)).re = ∫ x, g x * f' x := by
    rw [Lp.toTemperedDistributionCLM_apply, Lp.toTemperedDistribution_apply]
    have HH : (fun x => (SchwartzMap.convolution (ContinuousLinearMap.lsmul ℂ ℂ (E := ℂ)) (dyadicMollifierTest n 0)) φ x • v x) =ᵐ[volume]
        fun x => Complex.ofReal (g x * f' x) := by
      filter_upwards [hv] with x hx
      rw [hx, hf', smul_eq_mul, ← Complex.ofReal_mul, mul_comm]
    rw [integral_congr_ae HH, integral_complex_ofReal, Complex.ofReal_re]
  rw [hright] at hsrc
  rw [Complex.re_sum] at H
  simp_rw [hbal] at H
  rw [Finset.sum_add_distrib, ← integral_finsetSum _ (fun i _ => hAi i),
    ← integral_finsetSum _ (fun i _ => hTi i)] at H
  have hbulk (x : (EuclideanSpace ℝ (Fin d))) : χ x * vecDot (S x - matVecMul (κ x) (D x)) (D x) =
      ∑ i, A i x * S x i := by
    have hskew : vecDot (matVecMul (κ x) (D x)) (D x) = 0 := by
      have hh : vecDot (matVecMul (κ x) (D x)) (D x) =
          -vecDot (matVecMul (κ x) (D x)) (D x) := by
        conv_lhs => rw [← vecDot_matVecMul_transpose, hκ x, neg_matVecMul, vecDot_neg_right, vecDot_comm]
      linarith only [hh]
    rw [sub_eq_add_neg, vecDot_add_left, vecDot_neg_left, hskew, neg_zero, add_zero, vecDot, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by dsimp only [A]; ring
  have hcross (x : (EuclideanSpace ℝ (Fin d))) : vecDot (S x) (fun i => U x * fderiv ℝ χ x (EuclideanSpace.single (𝕜 := ℝ) i 1)) =
      ∑ i, T i x * S x i := by
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  simp only [hbulk, hcross]
  change (∫ x, f x * dyadicSmooth n g x) = _ at hsrc
  rw [hsrc]
  linarith only [H]

end SpontaneousStochasticity.Domain
