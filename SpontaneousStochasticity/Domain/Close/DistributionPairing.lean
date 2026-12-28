module

public import SpontaneousStochasticity.Endpoint.DistributionMollifier
public import Mathlib.Analysis.Distribution.Sobolev
import SpontaneousStochasticity.Domain.Close.BesselTest
import SpontaneousStochasticity.Fractional.Duality
public import Mathlib.Analysis.Fourier.Convolution
import Mathlib.Topology.Sequences

/-! # Moving the dyadic smoothing from a distribution to its test -/

public section

namespace SpontaneousStochasticity.Domain

open Endpoint Filter Function FourierTransform MeasureTheory TemperedDistribution
open scoped ENNReal Convolution SchwartzMap Topology

variable {d : ℕ}

private theorem domain_kernel_test_bessel_norm (s : ℝ) (n : ℕ) (x : (EuclideanSpace ℝ (Fin d))) :
    ‖(SchwartzMap.fourierMultiplierCLM ℂ ((fun x : (EuclideanSpace ℝ (Fin d)) => Complex.ofReal ((1 + ‖x‖ ^ 2) ^ (s / 2)))) (dyadicMollifierTest n x)).toLp 2 volume‖ =
      ‖(SchwartzMap.fourierMultiplierCLM ℂ ((fun x : (EuclideanSpace ℝ (Fin d)) => Complex.ofReal ((1 + ‖x‖ ^ 2) ^ (s / 2)))) (dyadicMollifierTest n (0 : (EuclideanSpace ℝ (Fin d))))).toLp 2 volume‖ := by
  let K (y : (EuclideanSpace ℝ (Fin d))) : ℂ := dyadicMollifierTest n 0 y
  have he : (dyadicMollifierTest n x : (EuclideanSpace ℝ (Fin d)) → ℂ) = K ∘ fun y => y + -x := by
    funext y
    simp only [Function.comp_apply, K, dyadicMollifierTest_apply, neg_add_rev, neg_neg, sub_eq_add_neg, zero_add]
  have hphase (ξ : (EuclideanSpace ℝ (Fin d))) :
      𝓕 (dyadicMollifierTest n x : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) ξ =
        Real.fourierChar (inner ℝ (-x) ξ) • 𝓕 (dyadicMollifierTest n (0 : (EuclideanSpace ℝ (Fin d))) : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) ξ := by
    rw [SchwartzMap.fourier_coe, SchwartzMap.fourier_coe, he]
    exact congrFun (VectorFourier.fourierIntegral_comp_add_right Real.fourierChar volume
      (innerSL ℝ).toLinearMap₁₂ K (-x)) ξ
  rw [← Lp.norm_fourier_eq, ← Lp.norm_fourier_eq ((SchwartzMap.fourierMultiplierCLM ℂ ((fun x : (EuclideanSpace ℝ (Fin d)) => Complex.ofReal ((1 + ‖x‖ ^ 2) ^ (s / 2)))) (dyadicMollifierTest n (0 : (EuclideanSpace ℝ (Fin d))))).toLp 2 volume),
    SchwartzMap.toLp_fourier_eq, SchwartzMap.toLp_fourier_eq]
  simp only [SchwartzMap.fourierMultiplierCLM_apply, FourierTransform.fourier_fourierInv_eq, Lp.norm_def]
  congr 1
  apply eLpNorm_congr_norm_ae (Lp.aestronglyMeasurable _) (Lp.aestronglyMeasurable _)
  let A (y : (EuclideanSpace ℝ (Fin d))) := SchwartzMap.smulLeftCLM ℂ ((fun x : (EuclideanSpace ℝ (Fin d)) => Complex.ofReal ((1 + ‖x‖ ^ 2) ^ (s / 2)))) (𝓕 (dyadicMollifierTest n y))
  have hg : ((fun x : (EuclideanSpace ℝ (Fin d)) => Complex.ofReal ((1 + ‖x‖ ^ 2) ^ (s / 2)))).HasTemperateGrowth := by fun_prop
  filter_upwards [(A x).coeFn_toLp 2 volume, (A 0).coeFn_toLp 2 volume] with ξ h₁ h₂
  rw [h₁, h₂, SchwartzMap.smulLeftCLM_apply_apply hg, SchwartzMap.smulLeftCLM_apply_apply hg,
    hphase, smul_eq_mul, smul_eq_mul, norm_mul, norm_mul, Circle.norm_smul]

private theorem domain_smooth_integral_schwartz (n : ℕ) (a φ : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) :
    (∫ x, φ x * dyadicSmoothDistribution n (a : 𝓢'(EuclideanSpace ℝ (Fin d), ℂ)) x) =
      (a : 𝓢'(EuclideanSpace ℝ (Fin d), ℂ)) (SchwartzMap.convolution (ContinuousLinearMap.lsmul ℂ ℂ (E := ℂ)) (dyadicMollifierTest n 0) φ) := by
  let K := dyadicMollifierTest n (0 : (EuclideanSpace ℝ (Fin d)))
  let F (x y : (EuclideanSpace ℝ (Fin d))) := φ x * K (y - x) * a y
  have hK : HasCompactSupport K := by
    apply (isCompact_closedBall (0 : (EuclideanSpace ℝ (Fin d))) ((2 : ℝ)⁻¹ ^ n)).of_isClosed_subset (isClosed_tsupport K)
    exact closure_minimal ((support_dyadicMollifierTest_subset_ball n (0 : (EuclideanSpace ℝ (Fin d)))).trans
      Metric.ball_subset_closedBall) Metric.isClosed_closedBall
  obtain ⟨R, hR⟩ := hK.exists_bound_of_continuous K.continuous
  have hI : Integrable (uncurry F) ((volume : Measure (EuclideanSpace ℝ (Fin d))).prod volume) := by
    have hdom := ((φ.integrable (μ := volume)).norm.mul_prod (a.integrable (μ := volume)).norm).const_mul R
    refine hdom.mono' ?_ (.of_forall fun p => ?_)
    · exact (show Continuous (uncurry F) from by dsimp [F, uncurry]; fun_prop).aestronglyMeasurable
    · change ‖φ p.1 * K (p.2 - p.1) * a p.2‖ ≤ R * (‖φ p.1‖ * ‖a p.2‖)
      rw [norm_mul, norm_mul, mul_left_comm R, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hR _) (norm_nonneg _)) (norm_nonneg _)
  calc
    _ = ∫ x, ∫ y, F x y := by
      apply integral_congr_ae
      refine .of_forall fun x => ?_
      change φ x * (a : 𝓢'(EuclideanSpace ℝ (Fin d), ℂ)) (dyadicMollifierTest n x) = _
      rw [SchwartzMap.coe_apply, ← integral_const_mul]
      apply integral_congr_ae
      exact .of_forall fun y => by
        simp only [F, K, dyadicMollifierTest_apply, zero_sub, neg_sub, smul_eq_mul, mul_assoc]
    _ = ∫ y, ∫ x, F x y := integral_integral_swap hI
    _ = _ := by
      rw [SchwartzMap.coe_apply]
      apply integral_congr_ae
      refine .of_forall fun y => ?_
      change (∫ x, F x y) = (SchwartzMap.convolution (ContinuousLinearMap.lsmul ℂ ℂ (E := ℂ)) K φ y) • a y
      rw [SchwartzMap.convolution_apply, smul_eq_mul, convolution_lsmul_swap, ← integral_mul_const]
      apply integral_congr_ae
      exact .of_forall fun x => by
        change (φ x * K (y - x)) * a y = (K (y - x) * φ x) * a y
        rw [mul_comm (φ x)]

/-- Distributional smoothing can be transferred to the Schwartz test in
the integral. The test convolution uses the reflected compact kernel. -/
theorem domain_mollified_dist_pairing {s : ℝ} (n : ℕ) (D : 𝓢'(EuclideanSpace ℝ (Fin d), ℂ))
    (v : (Lp (α := EuclideanSpace ℝ (Fin d)) ℂ 2 volume)) (hv : besselPotential _ ℂ (-s) D = Lp.toTemperedDistributionCLM ℂ volume 2 v) (φ : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) :
    Integrable (fun x => φ x * dyadicSmoothDistribution n D x) volume ∧
    (∫ x, φ x * dyadicSmoothDistribution n D x) =
      D (SchwartzMap.convolution (ContinuousLinearMap.lsmul ℂ ℂ (E := ℂ)) (dyadicMollifierTest n 0) φ) := by
  have hd : DenseRange (fun φ : 𝓢(EuclideanSpace ℝ (Fin d), ℂ) => φ.toLp 2 volume) :=
    SchwartzMap.denseRange_toLpCLM (p := 2) ENNReal.ofNat_ne_top
  obtain ⟨u, hu, hlim⟩ := mem_closure_iff_seq_limit.mp (hd v)
  choose q hq using hu
  let A (k : ℕ) := SchwartzMap.fourierMultiplierCLM ℂ ((fun x : (EuclideanSpace ℝ (Fin d)) => Complex.ofReal ((1 + ‖x‖ ^ 2) ^ (s / 2)))) (q k)
  let J (k : ℕ) : 𝓢'(EuclideanSpace ℝ (Fin d), ℂ) := A k
  have hV (k : ℕ) : besselPotential _ ℂ (-s) (J k) = Lp.toTemperedDistributionCLM ℂ volume 2 (u k) := by
    have H := domain_bessel_schwartz_toLp s (q k)
    rw [Lp.toTemperedDistribution_toLp_eq, Lp.toTemperedDistribution_toLp_eq] at H
    exact (besselPotential_neg_apply_eq_iff s _ _).mpr (by
      change besselPotential _ ℂ s (Lp.toTemperedDistribution (u k)) = _
      rw [← hq k, Lp.toTemperedDistribution_toLp_eq]
      exact H)
  have he : Tendsto J atTop (𝓝 D) := by
    have h := ((besselPotential _ ℂ s ∘L (Lp.toTemperedDistributionCLM ℂ (volume : Measure (EuclideanSpace ℝ (Fin d))) 2)).continuous.tendsto v).comp hlim
    have h₀ := (besselPotential_neg_apply_eq_iff s _ _).mp hv
    change besselPotential _ ℂ s (Lp.toTemperedDistributionCLM ℂ volume 2 v) = D at h₀
    rw [show (besselPotential _ ℂ s ∘L (Lp.toTemperedDistributionCLM ℂ (volume : Measure (EuclideanSpace ℝ (Fin d))) 2)) v = D from h₀] at h
    exact h.congr (fun k => ((besselPotential_neg_apply_eq_iff s _ _).mp (hV k)).symm |> Eq.symm)
  obtain ⟨M, hM⟩ := (Metric.isBounded_range_of_tendsto u hlim).exists_norm_le
  let R := M * ‖(SchwartzMap.fourierMultiplierCLM ℂ ((fun x : (EuclideanSpace ℝ (Fin d)) => Complex.ofReal ((1 + ‖x‖ ^ 2) ^ (s / 2)))) (dyadicMollifierTest n (0 : (EuclideanSpace ℝ (Fin d))))).toLp 2 volume‖
  have hM₀ : 0 ≤ M := (norm_nonneg _).trans (hM _ (Set.mem_range_self 0))
  have hpoint (x : (EuclideanSpace ℝ (Fin d))) : Tendsto (fun k => φ x * dyadicSmoothDistribution n (J k) x) atTop
      (𝓝 (φ x * dyadicSmoothDistribution n D x)) :=
    ((continuous_eval_const (dyadicMollifierTest n x)).tendsto D |>.comp he).const_mul (φ x)
  have hmeas (k : ℕ) : Continuous (fun x => φ x * dyadicSmoothDistribution n (J k) x) := by
    have H : J k = Lp.toTemperedDistribution ((A k).toLp 2 volume) :=
      (Lp.toTemperedDistribution_toLp_eq (A k)).symm
    rw [H]
    simp only [dyadicSmoothDistribution_toTemperedDistribution]
    exact φ.continuous.mul ((contDiff_dyadicSmooth_of_locallyIntegrable n
      ((Lp.memLp ((A k).toLp 2 volume)).locallyIntegrable (by norm_num))).continuous)
  have hbound (k : ℕ) (x : (EuclideanSpace ℝ (Fin d))) :
      ‖φ x * dyadicSmoothDistribution n (J k) x‖ ≤ R * ‖φ x‖ := by
    have hx := (Fractional.exists_negative_bessel_norm_le_iff_test_bound s (J k) hM₀).mp
      ⟨u k, hV k, hM _ (Set.mem_range_self k)⟩ (dyadicMollifierTest n x)
    rw [domain_kernel_test_bessel_norm s n x] at hx
    rw [norm_mul, mul_comm R]
    exact mul_le_mul_of_nonneg_left hx (norm_nonneg _)
  have hdom := (φ.integrable (μ := volume)).norm.const_mul R
  have hInt : Integrable (fun x => φ x * dyadicSmoothDistribution n D x) volume := by
    apply hdom.mono' (aestronglyMeasurable_of_tendsto_ae atTop
      (fun i => (hmeas i).aestronglyMeasurable) (.of_forall hpoint))
    exact .of_forall fun x => le_of_tendsto' (hpoint x).norm (fun k => hbound k x)
  refine ⟨hInt, ?_⟩
  have hI := tendsto_integral_of_dominated_convergence (fun x => R * ‖φ x‖)
    (fun k => (hmeas k).aestronglyMeasurable) hdom
    (fun k => .of_forall (hbound k)) (.of_forall hpoint)
  have hJ := ((continuous_eval_const
    (SchwartzMap.convolution (ContinuousLinearMap.lsmul ℂ ℂ (E := ℂ)) (dyadicMollifierTest n 0) φ)).tendsto D).comp he
  exact tendsto_nhds_unique hI (hJ.congr fun k => (domain_smooth_integral_schwartz n (A k) φ).symm)

end SpontaneousStochasticity.Domain
