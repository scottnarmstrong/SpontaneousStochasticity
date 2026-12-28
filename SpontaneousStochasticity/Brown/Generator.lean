module

public import SpontaneousStochasticity.Brown.Feller
public import Homogenization.Sobolev.Foundations.EuclideanL2CZ
public import MarkovProcess.Semigroup.Generator
import SpontaneousStochasticity.Brown.GaussianMoments
import SpontaneousStochasticity.Brown.Taylor
import MarkovProcess.Trajectory.DynkinMartingale

/-!
# The scalar Laplacian is the Brownian generator

The Gaussian average of the linear Taylor term vanishes. The quadratic
term averages to the coordinate Laplacian, and the cubic remainder is
uniformly of order `t^(3/2)` for a smooth compact test.
-/

public section

namespace SpontaneousStochasticity.Brown

open Homogenization MarkovProcess MarkovProcess.SubMarkovKernelSemigroup
open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped ENNReal NNReal ZeroAtInfty

variable {d : ℕ}

local notation "μG" => Measure.pi (fun _ : Fin d => gaussianReal 0 1)

private theorem brownianHeat_taylor_bound (sigma : Set.Ioi (0 : ℝ))
    (f : C₀(Vec d, ℝ)) (hf : ContDiff ℝ (⊤ : ℕ∞) (f : Vec d → ℝ))
    {M : ℝ} (hM : ∀ x, ‖iteratedFDeriv ℝ 3 (f : Vec d → ℝ) x‖ ≤ M)
    (t : NNReal) (x : Vec d) :
    let a := Real.sqrt (brownianVarianceRate sigma * t : NNReal)
    ‖kernelIntegral (brownianHeatSemigroup d sigma t) f x - f x -
      a ^ 2 / 2 * euclideanCoordLaplacian (f : Vec d → ℝ) x‖ ≤
      M * a ^ 3 / 2 * ∫ z : Vec d, ‖z‖ ^ 3 ∂μG := by
  intro a
  let L := fderiv ℝ (f : Vec d → ℝ) x
  let B := fderiv ℝ (fderiv ℝ (f : Vec d → ℝ)) x
  have hL : Integrable (fun z : Vec d => L z) μG :=
    L.integrable_comp ((brownianGaussian_memLp_id 1 (by simp)).integrable (by simp))
  have hB : Integrable (fun z : Vec d => B z z) μG := by
    have hInt := (brownianGaussian_memLp_id (d := d) 2 (by simp)).integrable_norm_pow'
    have hBound : Integrable (fun z : Vec d => ‖B‖ * ‖z‖ ^ 2) μG := hInt.const_mul _
    refine Integrable.mono' hBound ((B.continuous.clm_apply continuous_id).aestronglyMeasurable) ?_
    exact Eventually.of_forall fun z => calc
      ‖B z z‖ ≤ ‖B z‖ * ‖z‖ := (B z).le_opNorm z
      _ ≤ (‖B‖ * ‖z‖) * ‖z‖ := mul_le_mul_of_nonneg_right (B.le_opNorm z) (norm_nonneg z)
      _ = _ := by ring
  have hfInt : Integrable (fun z : Vec d => f (x + a • z)) μG :=
    Integrable.of_bound (f.continuous.comp (by fun_prop)).aestronglyMeasurable ‖f‖
      (Eventually.of_forall fun _ => norm_c0_apply_le _ _)
  have hDiag : (∫ z : Vec d, B z z ∂μG) = euclideanCoordLaplacian (f : Vec d → ℝ) x := by
    rw [brownianGaussian_integral_bilinear, euclideanCoordLaplacian]
    exact Finset.sum_congr rfl fun i _ =>
      (euclideanCoordSecondDeriv_eq_fderiv_fderiv hf i i x).symm
  let r (z : Vec d) := f (x + a • z) - f x - a * L z - a ^ 2 / 2 * B z z
  have hId : (∫ z, r z ∂μG) =
      kernelIntegral (brownianHeatSemigroup d sigma t) f x - f x -
        a ^ 2 / 2 * euclideanCoordLaplacian (f : Vec d → ℝ) x := by
    dsimp only [r]
    have hConst := integrable_const (μ := μG) (f x)
    have hfirst := integral_sub' hfInt hConst
    have hsecond := integral_sub' (hfInt.sub hConst) (hL.const_mul a)
    have hthird := integral_sub' ((hfInt.sub hConst).sub (hL.const_mul a))
      (hB.const_mul (a ^ 2 / 2))
    simp only [Pi.sub_apply] at hfirst hsecond hthird
    rw [hthird, hsecond, hfirst, integral_const, probReal_univ, one_smul,
      integral_const_mul, integral_const_mul, brownianGaussian_integral_linear L, mul_zero,
      sub_zero, hDiag, brownianHeat_kernelIntegral]
  have hNorm : Integrable (fun z : Vec d => ‖z‖ ^ 3) μG :=
    (brownianGaussian_memLp_id 3 (by simp)).integrable_norm_pow'
  have ha0 : 0 ≤ a := Real.sqrt_nonneg _
  rw [← hId, ← integral_const_mul]
  refine norm_integral_le_of_norm_le (hNorm.const_mul _) (Eventually.of_forall fun z => ?_)
  have h := brownian_taylor_remainder hf hM x (a • z)
  rw [iteratedFDeriv_two_apply] at h
  change ‖f (x + a • z) - f x - L (a • z) - (1 / 2 : ℝ) * B (a • z) (a • z)‖ ≤ _ at h
  simp only [map_smul, smul_apply, smul_eq_mul, norm_smul, Real.norm_of_nonneg ha0] at h
  convert h using 1
  · congr 1
    dsimp only [r]
    ring
  · ring

private theorem brownianHeat_differenceQuotient
    (sigma : Set.Ioi (0 : ℝ)) (f g : C₀(Vec d, ℝ))
    (hf : ContDiff ℝ (⊤ : ℕ∞) (f : Vec d → ℝ)) (hc : HasCompactSupport (f : Vec d → ℝ))
    (hg : ∀ x, g x = sigma.1 * euclideanCoordLaplacian (f : Vec d → ℝ) x) :
    Tendsto (fun t : NNReal => (t : ℝ)⁻¹ •
      ((brownianHeat_isFeller sigma).c0Semigroup t f - f)) (𝓝[>] 0) (𝓝 g) := by
  have h3 : (3 : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := by
    change ((3 : ℕ∞) : WithTop ℕ∞) ≤ _
    exact WithTop.coe_le_coe.2 le_top
  obtain ⟨M, hM⟩ := (hf.continuous_iteratedFDeriv (m := 3) h3).bounded_above_of_compact_support
    (hc.iteratedFDeriv 3)
  let a (t : NNReal) := Real.sqrt (brownianVarianceRate sigma * t : NNReal)
  let C := ∫ z : Vec d, ‖z‖ ^ 3 ∂μG
  let bound (t : NNReal) := M * sigma.1 * a t * C
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  have hC0 : 0 ≤ C := integral_nonneg fun _ => by positivity
  have hCont : Continuous bound := by
    unfold bound a
    fun_prop
  have hz : bound 0 = 0 := by simp [bound, a]
  have htend : Tendsto bound (𝓝[>] (0 : NNReal)) (𝓝 0) := by
    rw [← hz]
    exact hCont.continuousAt.continuousWithinAt
  apply Metric.tendsto_nhds.mpr
  intro eps heps
  filter_upwards [htend.eventually_lt_const heps, eventually_mem_nhdsWithin] with t ht ht0
  have htR : 0 < (t : ℝ) := NNReal.coe_pos.mpr ht0
  have ha : a t ^ 2 = 2 * sigma.1 * (t : ℝ) := by
    rw [show a t = Real.sqrt (brownianVarianceRate sigma * t : NNReal) from rfl, Real.sq_sqrt]
    · rfl
    · exact NNReal.coe_nonneg _
  rw [dist_eq_norm]
  refine lt_of_le_of_lt ?_ ht
  rw [← ZeroAtInftyContinuousMap.norm_toBCF_eq_norm]
  refine (BoundedContinuousFunction.norm_le ?_).2 fun x => ?_
  · exact mul_nonneg (mul_nonneg (mul_nonneg hM0 sigma.property.le) (Real.sqrt_nonneg _)) hC0
  change ‖(t : ℝ)⁻¹ * ((brownianHeat_isFeller sigma).c0Semigroup t f x - f x) - g x‖ ≤ _
  rw [IsFellerKernelSemigroup.c0Semigroup_apply_apply, hg]
  have halg : ∀ A b D : ℝ, (t : ℝ)⁻¹ * (A - b) - sigma.1 * D =
      (t : ℝ)⁻¹ * (A - b - a t ^ 2 / 2 * D) := by
    intro A b D
    rw [ha]
    field_simp
  rw [halg, norm_mul, Real.norm_of_nonneg (inv_nonneg.mpr htR.le)]
  calc
    _ ≤ (t : ℝ)⁻¹ * (M * a t ^ 3 / 2 * C) :=
      mul_le_mul_of_nonneg_left (brownianHeat_taylor_bound sigma f hf hM t x) (inv_nonneg.mpr htR.le)
    _ = _ := by
      rw [show a t ^ 3 = a t ^ 2 * a t from pow_succ _ _, ha]
      dsimp only [bound]
      field_simp

/-- Smooth compactly supported tests are in the Brownian generator domain. -/
theorem brownianHeat_mem_generatorDomain (sigma : Set.Ioi (0 : ℝ)) (f : C₀(Vec d, ℝ))
    (hf : ContDiff ℝ (⊤ : ℕ∞) (f : Vec d → ℝ)) (hc : HasCompactSupport (f : Vec d → ℝ)) :
    f ∈ (brownianHeat_isFeller sigma).c0Semigroup.generatorDomain := by
  let g : C₀(Vec d, ℝ) :=
    ⟨⟨fun x => sigma.1 * euclideanCoordLaplacian (f : Vec d → ℝ) x,
      continuous_const.mul (contDiff_euclideanCoordLaplacian hf).continuous⟩,
      (show HasCompactSupport ((fun _ : Vec d => sigma.1) *
        euclideanCoordLaplacian (f : Vec d → ℝ)) from
        (hasCompactSupport_euclideanCoordLaplacian hc).mul_left).is_zero_at_infty⟩
  exact (brownianHeat_isFeller sigma).c0Semigroup.mem_generatorDomain_of_tendsto
    (brownianHeat_differenceQuotient sigma f g hf hc fun _ => rfl)

/-- The generator on smooth compact tests is exactly `σ Δ`. -/
theorem brownianHeat_generator_apply (sigma : Set.Ioi (0 : ℝ)) (f : C₀(Vec d, ℝ))
    (hf : ContDiff ℝ (⊤ : ℕ∞) (f : Vec d → ℝ)) (hc : HasCompactSupport (f : Vec d → ℝ))
    (x : Vec d) :
    (brownianHeat_isFeller sigma).c0Semigroup.generator
      ⟨f, brownianHeat_mem_generatorDomain sigma f hf hc⟩ x =
      sigma.1 * euclideanCoordLaplacian (f : Vec d → ℝ) x := by
  let g : C₀(Vec d, ℝ) :=
    ⟨⟨fun x => sigma.1 * euclideanCoordLaplacian (f : Vec d → ℝ) x,
      continuous_const.mul (contDiff_euclideanCoordLaplacian hf).continuous⟩,
      (show HasCompactSupport ((fun _ : Vec d => sigma.1) *
        euclideanCoordLaplacian (f : Vec d → ℝ)) from
        (hasCompactSupport_euclideanCoordLaplacian hc).mul_left).is_zero_at_infty⟩
  exact DFunLike.congr_fun
    ((brownianHeat_isFeller sigma).c0Semigroup.generator_mk_eq
      (brownianHeat_differenceQuotient sigma f g hf hc fun _ => rfl)) x

end SpontaneousStochasticity.Brown
