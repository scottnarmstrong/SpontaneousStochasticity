module

public import SpontaneousStochasticity.Newton.Kernel
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import SpontaneousStochasticity.Newton.Radial
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! # Distributional divergence of the Newtonian kernel

In polar coordinates, the radial Jacobian cancels the inverse power in the kernel.
The fundamental theorem of calculus on each ray then gives the evaluation at the pole.
-/

public section

open MeasureTheory Set Metric Function
open scoped ENNReal NNReal

namespace SpontaneousStochasticity.Newton

variable {d : ℕ}

private theorem centered_integrable (hd : 0 < d) {φ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hφ : ContDiff ℝ 1 φ) (hc : HasCompactSupport φ) :
    Integrable (fun x => fderiv ℝ φ x (newtonKernel x)) := by
  obtain ⟨R, hR, hball⟩ := hc.isBounded.exists_pos_norm_lt
  have hc' : HasCompactSupport (fderiv ℝ φ) := hc.fderiv ℝ
  obtain ⟨C, hC⟩ := (hφ.continuous_fderiv one_ne_zero).bounded_above_of_compact_support hc'
  have hf : Continuous (fderiv ℝ φ) := hφ.continuous_fderiv one_ne_zero
  have hev : Continuous (fun p : ((EuclideanSpace ℝ (Fin d)) →L[ℝ] ℝ) × EuclideanSpace ℝ (Fin d) => p.1 p.2) :=
    continuous_fst.clm_apply continuous_snd
  have hm : Measurable (fun x => fderiv ℝ φ x (newtonKernel x)) :=
    hev.measurable.comp (hf.measurable.prodMk newton_kernel_measurable)
  refine (integrableOn_iff_integrable_of_support_subset (s := ball (0 : EuclideanSpace ℝ (Fin d)) R) ?_).mp ?_
  · intro x hx
    refine mem_ball_zero_iff.mpr (hball x ?_)
    by_contra hn
    exact hx (by simp [fderiv_of_notMem_tsupport ℝ hn])
  have hi := newton_radial_integrable (R := R) hd (s := 0) zero_lt_one
  simp only [sub_zero] at hi
  refine (hi.const_mul (max 0 C * (newtonSphereArea d)⁻¹)).mono' hm.aestronglyMeasurable ?_
  exact Filter.Eventually.of_forall fun x => by
    rw [mul_assoc]
    exact (ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul ((hC x).trans (le_max_right _ _)) (newton_kernel_norm_le hd x)
        (norm_nonneg _) (le_max_left _ _))

private theorem ray_integral {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hφ : ContDiff ℝ 1 φ)
    (hc : HasCompactSupport φ) (θ : sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :
    (∫ r in Ioi (0 : ℝ), fderiv ℝ φ (r • (θ : EuclideanSpace ℝ (Fin d))) (θ : EuclideanSpace ℝ (Fin d))) = -φ 0 := by
  obtain ⟨R, hR, hball⟩ := hc.isBounded.exists_pos_norm_lt
  have hθ : ‖(θ : EuclideanSpace ℝ (Fin d))‖ = 1 := mem_sphere_zero_iff_norm.mp θ.property
  have hnot (r : ℝ) (hr : R ≤ r) : r • (θ : EuclideanSpace ℝ (Fin d)) ∉ tsupport φ := by
    intro hm
    have := hball _ hm
    rw [norm_smul, Real.norm_of_nonneg (hR.le.trans hr), hθ, mul_one] at this
    exact (not_lt_of_ge hr) this
  have hc' : Continuous (fun r : ℝ => fderiv ℝ φ (r • (θ : EuclideanSpace ℝ (Fin d))) (θ : EuclideanSpace ℝ (Fin d))) := by
    have h := hφ.continuous_fderiv one_ne_zero
    fun_prop
  have hd (r : ℝ) :
      HasDerivAt (fun t : ℝ => φ (t • (θ : EuclideanSpace ℝ (Fin d)))) (fderiv ℝ φ (r • (θ : EuclideanSpace ℝ (Fin d))) θ) r := by
    have h := (hasDerivAt_id r).smul_const (θ : EuclideanSpace ℝ (Fin d))
    simp only [id_eq, one_smul] at h
    exact ((hφ.differentiable one_ne_zero).differentiableAt.hasFDerivAt).comp_hasDerivAt r h
  have hRzero : φ (R • (θ : EuclideanSpace ℝ (Fin d))) = 0 := image_eq_zero_of_notMem_tsupport (hnot R le_rfl)
  calc
    _ = ∫ r in Ioc (0 : ℝ) R, fderiv ℝ φ (r • (θ : EuclideanSpace ℝ (Fin d))) (θ : EuclideanSpace ℝ (Fin d)) := by
      rw [← Iic_inter_Ioi, ← Measure.restrict_restrict measurableSet_Iic, ← integral_indicator measurableSet_Iic]
      refine setIntegral_congr_fun measurableSet_Ioi fun r _ => ?_
      by_cases hr : r ≤ R
      · rw [indicator_of_mem (mem_Iic.mpr hr)]
      · rw [indicator_of_notMem (fun hr' : r ∈ Iic R => hr hr'),
          fderiv_of_notMem_tsupport ℝ (hnot r (le_of_not_ge hr)), zero_apply]
    _ = _ := by
      rw [← intervalIntegral.integral_of_le hR.le,
        intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ => hd r) (hc'.intervalIntegrable _ _),
        hRzero, zero_smul, zero_sub]

private theorem polar_integral {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hd : 0 < d) (hφ : ContDiff ℝ 1 φ)
    (hc : HasCompactSupport φ) :
    (∫ x, fderiv ℝ φ x (newtonKernel x)) = -φ 0 := by
  let : Nontrivial (EuclideanSpace ℝ (Fin d)) := Module.nontrivial_of_finrank_pos (R := ℝ) (by rwa [finrank_euclideanSpace_fin])
  let μ : Measure (EuclideanSpace ℝ (Fin d)) := volume
  let e := homeomorphUnitSphereProd (EuclideanSpace ℝ (Fin d))
  let F : EuclideanSpace ℝ (Fin d) → ℝ := fun x => fderiv ℝ φ x (newtonKernel x)
  let G : sphere (0 : EuclideanSpace ℝ (Fin d)) 1 × Ioi (0 : ℝ) → ℝ := fun p => F ((p.2 : ℝ) • (p.1 : EuclideanSpace ℝ (Fin d)))
  have he : MeasurePreserving e (μ.comap Subtype.val) (μ.toSphere.prod (Measure.volumeIoiPow (d - 1))) := by
    simpa only [finrank_euclideanSpace_fin] using μ.measurePreserving_homeomorphUnitSphereProd
  have hcomp (x : ({(0 : EuclideanSpace ℝ (Fin d))}ᶜ : Set (EuclideanSpace ℝ (Fin d)))) : G (e x) = F x := by
    have h := congrArg Subtype.val (e.symm_apply_apply x)
    rw [homeomorphUnitSphereProd_symm_apply_coe] at h
    exact congrArg F h
  have hi : Integrable G (μ.toSphere.prod (Measure.volumeIoiPow (d - 1))) := by
    apply (he.integrable_comp_emb e.measurableEmbedding).mp
    have hf : Integrable F μ := centered_integrable hd hφ hc
    have hf' : Integrable (F ∘ Subtype.val) (μ.comap (Subtype.val : ({(0 : EuclideanSpace ℝ (Fin d))}ᶜ : Set (EuclideanSpace ℝ (Fin d))) → (EuclideanSpace ℝ (Fin d)))) :=
      (integrableOn_iff_comap_subtypeVal (measurableSet_singleton (0 : EuclideanSpace ℝ (Fin d))).compl).mp hf.integrableOn
    exact hf'.congr (Filter.Eventually.of_forall fun x => (hcomp x).symm)
  have hray (θ : sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :
      (∫ r : Ioi (0 : ℝ), G (θ, r) ∂Measure.volumeIoiPow (d - 1)) =
        (newtonSphereArea d)⁻¹ * (-φ 0) := by
    let w : ℝ → ℝ≥0 := fun r => Real.toNNReal (r ^ (d - 1))
    have hw : Measurable w := (measurable_id.pow_const _).real_toNNReal
    have hw' : ∀ r : Ioi (0 : ℝ), (w r : ℝ≥0∞) = ENNReal.ofReal ((r : ℝ) ^ (d - 1)) :=
      fun _ => rfl
    simp only [Measure.volumeIoiPow, ← hw']
    have hwsub : Measurable (fun r : Ioi (0 : ℝ) => w r) := hw.comp measurable_subtype_coe
    rw [integral_withDensity_eq_integral_smul hwsub (fun r => G (θ, r))]
    change (∫ r : Ioi (0 : ℝ), w r • G (θ, r) ∂volume.comap Subtype.val) = _
    rw [integral_subtype_comap measurableSet_Ioi (fun r => w r • F (r • (θ : EuclideanSpace ℝ (Fin d))))]
    calc
      _ = ∫ r in Ioi (0 : ℝ), (newtonSphereArea d)⁻¹ * fderiv ℝ φ (r • (θ : EuclideanSpace ℝ (Fin d))) θ := by
        refine setIntegral_congr_fun measurableSet_Ioi fun r (hr : 0 < r) => ?_
        have hθ : ‖(θ : EuclideanSpace ℝ (Fin d))‖ = 1 := mem_sphere_zero_iff_norm.mp θ.property
        have hn : ‖r • (θ : EuclideanSpace ℝ (Fin d))‖ = r := by rw [norm_smul, Real.norm_of_nonneg hr.le, hθ, mul_one]
        simp only [w, NNReal.smul_def, Real.coe_toNNReal _ (pow_nonneg hr.le _),
          F, newtonKernel, hn, map_smul, smul_eq_mul]
        have heq : r ^ (d - 1) * r = r ^ d := by rw [← pow_succ, Nat.sub_add_cancel hd]
        calc
          _ = (newtonSphereArea d)⁻¹ * (r ^ (d - 1) * r) * (r ^ d)⁻¹ *
                fderiv ℝ φ (r • (θ : EuclideanSpace ℝ (Fin d))) θ := by ring
          _ = _ := by rw [heq, mul_assoc ((newtonSphereArea d)⁻¹),
            mul_inv_cancel₀ (pow_ne_zero _ hr.ne'), mul_one]
      _ = _ := by rw [integral_const_mul, ray_integral hφ hc]
  calc
    (∫ x, F x ∂μ) = ∫ x : ({(0 : EuclideanSpace ℝ (Fin d))}ᶜ : Set (EuclideanSpace ℝ (Fin d))), F x ∂μ.comap Subtype.val := by
      rw [integral_subtype_comap (measurableSet_singleton (0 : EuclideanSpace ℝ (Fin d))).compl F, restrict_compl_singleton]
    _ = ∫ p, G p ∂μ.toSphere.prod (Measure.volumeIoiPow (d - 1)) := by
      rw [← he.integral_comp e.measurableEmbedding]
      exact integral_congr_ae (Filter.Eventually.of_forall fun x => (hcomp x).symm)
    _ = _ := by
      rw [integral_prod G hi]
      simp_rw [hray]
      rw [integral_const, smul_eq_mul, newton_sphereArea_eq, ← mul_assoc,
        mul_inv_cancel₀ (newton_sphereArea_pos hd).ne', one_mul]

/-- The normalized kernel has distributional divergence equal to the unit mass at its pole. -/
theorem newton_kernel_distributional_divergence (hd : 0 < d) {φ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hφ : ContDiff ℝ 1 φ) (hc : HasCompactSupport φ) (y : EuclideanSpace ℝ (Fin d)) :
    (∫ x, fderiv ℝ φ x (newtonKernel (x - y))) = -φ y := by
  let ψ : EuclideanSpace ℝ (Fin d) → ℝ := fun x => φ (x + y)
  have hψ : ContDiff ℝ 1 ψ := hφ.comp (contDiff_id.add contDiff_const)
  have hψc : HasCompactSupport ψ := hc.comp_homeomorph (Homeomorph.addRight y)
  rw [← integral_add_right_eq_self (fun x => fderiv ℝ φ x (newtonKernel (x - y))) y]
  simp only [add_sub_cancel_right]
  have hderiv (x : EuclideanSpace ℝ (Fin d)) : fderiv ℝ ψ x = fderiv ℝ φ (x + y) := by
    exact (hφ.differentiable one_ne_zero).differentiableAt.hasFDerivAt.comp x
      ((hasFDerivAt_id x).add_const y) |>.fderiv.trans (by simp)
  simp_rw [← hderiv]
  exact polar_integral hd hψ hψc |>.trans (by simp [ψ])

end SpontaneousStochasticity.Newton
