module

public import SpontaneousStochasticity.Endpoint.MollifierDerivative
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts

/-! # Cancellation and L¹ scaling of the directional mollifier derivative -/

public section

namespace SpontaneousStochasticity.Endpoint

open Function MeasureTheory Filter
open scoped ENNReal ContDiff Topology

variable {d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

/-- Differentiated kernel in the direction `m`. -/
@[expose] noncomputable def dyadicMollifierDeriv (n : ℕ) (m x : E) : ℝ :=
  fderiv ℝ (dyadicMollifier n : E → ℝ) x m

theorem dyadicMollifierDeriv_contDiff (n : ℕ) (m : E) :
    ContDiff ℝ ∞ (dyadicMollifierDeriv n m) :=
  ((dyadicMollifier_contDiff n).fderiv_right (by simp)).clm_apply contDiff_const

theorem dyadicMollifierDeriv_hasCompactSupport (n : ℕ) (m : E) :
    HasCompactSupport (dyadicMollifierDeriv n m) :=
  (hasCompactSupport_dyadicMollifier n).fderiv_apply ℝ m

theorem dyadicMollifierDeriv_eq_zero (n : ℕ) (m : E) {x : E}
    (hx : (2 : ℝ)⁻¹ ^ n < ‖x‖) : dyadicMollifierDeriv n m x = 0 := by
  have hh : ∀ᶠ y : E in 𝓝 x, (2 : ℝ)⁻¹ ^ n < ‖y‖ :=
    continuousAt_const.eventually_lt continuous_norm.continuousAt hx
  have he : (dyadicMollifier n : E → ℝ) =ᶠ[𝓝 x] fun _ => 0 :=
    hh.mono fun _ h => dyadicMollifier_eq_zero n h.le
  rw [dyadicMollifierDeriv, he.fderiv_eq, fderiv_const_apply, zero_apply]

theorem dyadicMollifierDeriv_scale (n : ℕ) (m x : E) :
    dyadicMollifierDeriv n m x =
      (2 : ℝ) ^ (n * d) * (2 : ℝ) ^ n * dyadicMollifierDeriv 0 m ((2 : ℝ) ^ n • x) := by
  let t : ℝ := (2 : ℝ) ^ n
  let L : E →L[ℝ] E := t • ContinuousLinearMap.id ℝ E
  have hbase : HasFDerivAt (dyadicMollifier 0 : E → ℝ)
      (fderiv ℝ (dyadicMollifier 0 : E → ℝ) (t • x)) (t • x) :=
    ((dyadicMollifier_contDiff 0).differentiable (by simp)).differentiableAt.hasFDerivAt
  have h := (hbase.comp x L.hasFDerivAt).const_mul ((2 : ℝ) ^ (n * d))
  have he : (dyadicMollifier n : E → ℝ) =
      fun y => (2 : ℝ) ^ (n * d) * dyadicMollifier 0 (L y) := by
    funext y
    simp only [dyadicMollifier, Nat.zero_mul, pow_zero, one_mul, one_smul,
      L, smul_apply, ContinuousLinearMap.id_apply, t]
  have h' : HasFDerivAt (dyadicMollifier n : E → ℝ)
      ((2 : ℝ) ^ (n * d) • (fderiv ℝ (dyadicMollifier 0 : E → ℝ) (t • x)).comp L) x :=
    he.symm ▸ h
  rw [dyadicMollifierDeriv, h'.fderiv, smul_apply, ContinuousLinearMap.comp_apply,
    show L m = t • m from rfl, map_smul, smul_eq_mul, smul_eq_mul, mul_assoc]
  rfl

theorem integral_norm_dyadicMollifierDeriv (n : ℕ) (m : E) :
    ∫ x : E, ‖dyadicMollifierDeriv n m x‖ ∂volume =
      (2 : ℝ) ^ n * ∫ x : E, ‖dyadicMollifierDeriv 0 m x‖ ∂volume := by
  simp_rw [dyadicMollifierDeriv_scale n m, norm_mul,
    Real.norm_of_nonneg (by positivity : 0 ≤ (2 : ℝ) ^ (n * d)),
    Real.norm_of_nonneg (by positivity : 0 ≤ (2 : ℝ) ^ n), integral_const_mul]
  rw [Measure.integral_comp_smul_of_nonneg volume (fun x : E => ‖dyadicMollifierDeriv 0 m x‖)
      ((2 : ℝ) ^ n) (hR := by positivity),
    finrank_euclideanSpace_fin, smul_eq_mul, ← pow_mul]
  have hp : (2 : ℝ) ^ (n * d) ≠ 0 := by positivity
  field_simp

theorem integral_dyadicMollifierDeriv (n : ℕ) (m : E) :
    ∫ x : E, dyadicMollifierDeriv n m x ∂volume = 0 := by
  have hcont : Continuous (dyadicMollifierDeriv n m) := (dyadicMollifierDeriv_contDiff n m).continuous
  have hI := hcont.integrable_of_hasCompactSupport (μ := volume)
    (dyadicMollifierDeriv_hasCompactSupport n m)
  have ha := (dyadicMollifier_contDiff (d := d) n).continuous.integrable_of_hasCompactSupport
    (μ := volume) (hasCompactSupport_dyadicMollifier n)
  have he := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (v := m) (μ := volume)
    (f := fun _ : E => (1 : ℝ)) (g := dyadicMollifier n)
    (by simpa only [fderiv_const_apply, zero_apply, zero_mul] using
      (show Integrable (fun _ : E => (0 : ℝ)) volume from integrable_zero E ℝ volume))
    (by
      change Integrable (fun x => 1 * dyadicMollifierDeriv n m x) volume
      simpa only [one_mul] using hI)
    (by simpa only [one_mul] using ha)
    (fun _ _ => differentiableAt_const 1)
    (fun x _ => (dyadicMollifier_contDiff n).differentiable (by simp) x)
  simpa only [dyadicMollifierDeriv, one_mul, fderiv_const_apply,
    zero_apply, zero_mul, integral_zero, neg_zero] using he

end SpontaneousStochasticity.Endpoint
