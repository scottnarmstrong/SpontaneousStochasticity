module

public import SpontaneousStochasticity.Yaglom.Sphere.Defs
public import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! # Smooth radial cutoffs for the weak divergence theorem -/

public section

open Filter Metric Set
open scoped Topology

namespace SpontaneousStochasticity.Yaglom.Sphere

private noncomputable def cutoffSq (r R u : ℝ) : ℝ :=
  Real.smoothTransition ((R ^ 2 - u) / (R ^ 2 - r ^ 2))

/-- Radial profile of the cutoff that is one up to radius `r` and zero from radius `R`. -/
noncomputable def radialCutoff (r R t : ℝ) : ℝ := cutoffSq r R (t ^ 2)

/-- The nonnegative radial density given by minus the derivative of the cutoff. -/
@[expose] noncomputable def radialWeight (r R t : ℝ) : ℝ := -deriv (radialCutoff r R) t

/-- Smooth cutoff on a Euclidean space, parametrized by its inner and outer radii. -/
noncomputable def ballCutoff {d : ℕ} (r R : ℝ) (x : E d) : ℝ :=
  radialCutoff r R ‖x‖

private theorem contDiff_cutoffSq (r R : ℝ) : ContDiff ℝ (⊤ : ℕ∞) (cutoffSq r R) := by
  unfold cutoffSq
  exact Real.smoothTransition.contDiff.comp (by fun_prop)

private theorem contDiff_radialCutoff (r R : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (radialCutoff r R) := by
  unfold radialCutoff
  exact (contDiff_cutoffSq r R).comp (by fun_prop)

/-- The spatial cutoff is smooth, including at the origin. -/
theorem contDiff_ballCutoff {d : ℕ} (r R : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (ballCutoff (d := d) r R) := by
  unfold ballCutoff radialCutoff
  exact (contDiff_cutoffSq r R).comp (contDiff_norm_sq ℝ)

/-- The spatial cutoff depends only on the norm. -/
theorem ballCutoff_eq_radial {d : ℕ} (r R : ℝ) (x : E d) :
    ballCutoff r R x = radialCutoff r R ‖x‖ := by
  unfold ballCutoff
  rfl

/-- The radial cutoff takes values in the unit interval. -/
theorem radialCutoff_mem_Icc (r R t : ℝ) : radialCutoff r R t ∈ Icc (0 : ℝ) 1 :=
  ⟨by unfold radialCutoff cutoffSq; exact Real.smoothTransition.nonneg _,
    by unfold radialCutoff cutoffSq; exact Real.smoothTransition.le_one _⟩

private theorem sub_sq_pos {r R : ℝ} (hr : 0 ≤ r) (hR : r < R) : 0 < R ^ 2 - r ^ 2 := by
  have h := mul_pos (sub_pos.mpr hR) (by linarith : 0 < R + r)
  nlinarith only [h]

/-- At nonnegative radii up to the inner radius the cutoff is one. -/
theorem radialCutoff_eq_one {r R t : ℝ} (ht : 0 ≤ t) (htr : t ≤ r) (hR : r < R) :
    radialCutoff r R t = 1 := by
  unfold radialCutoff cutoffSq
  apply Real.smoothTransition.one_of_one_le
  rw [le_div_iff₀ (sub_sq_pos (ht.trans htr) hR), one_mul]
  have h : t ^ 2 ≤ r ^ 2 := pow_le_pow_left₀ ht htr 2
  linarith

/-- From the outer radius onwards the cutoff vanishes. -/
theorem radialCutoff_eq_zero {r R t : ℝ} (hr : 0 ≤ r) (hrR : r < R) (hRt : R ≤ t) :
    radialCutoff r R t = 0 := by
  unfold radialCutoff cutoffSq
  apply Real.smoothTransition.zero_of_nonpos
  apply div_nonpos_of_nonpos_of_nonneg _ (sub_sq_pos hr hrR).le
  exact sub_nonpos.mpr (pow_le_pow_left₀ (hr.trans hrR.le) hRt 2)

/-- The spatial cutoff has support in the closed ball of its outer radius. -/
theorem tsupport_ballCutoff_subset {d : ℕ} {r R : ℝ} (hr : 0 ≤ r) (hrR : r < R) :
    tsupport (ballCutoff (d := d) r R) ⊆ closedBall 0 R := by
  apply closure_minimal _ isClosed_closedBall
  intro x hx
  by_contra h
  exact hx (by
    rw [ballCutoff_eq_radial, radialCutoff_eq_zero hr hrR]
    exact le_of_not_ge (fun hxR ↦ h (mem_closedBall_zero_iff.mpr hxR)))

/-- The spatial cutoff is compactly supported. -/
theorem hasCompactSupport_ballCutoff {d : ℕ} {r R : ℝ} (hr : 0 ≤ r) (hrR : r < R) :
    HasCompactSupport (ballCutoff (d := d) r R) :=
  (isCompact_closedBall _ _).of_isClosed_subset (isClosed_tsupport _)
    (tsupport_ballCutoff_subset hr hrR)

private theorem deriv_radialCutoff (r R t : ℝ) :
    deriv (radialCutoff r R) t = deriv (cutoffSq r R) (t ^ 2) * (2 * t) := by
  have hq : Differentiable ℝ (cutoffSq r R) :=
    (contDiff_cutoffSq r R).differentiable (by simp)
  have ht := ((hq (t ^ 2)).hasDerivAt.comp t ((hasDerivAt_id t).pow 2)).deriv
  unfold radialCutoff
  simpa only [Function.comp_def, Pi.pow_apply, id_eq, Nat.cast_ofNat, Nat.reduceSub,
    pow_one, mul_one] using ht

/-- Differentiating a radial test function at a positive radius gives its radial derivative
times the normal component. -/
theorem fderiv_ballCutoff_smul {d : ℕ} (r R t : ℝ) (ht : 0 < t)
    (e : S d) (v : E d) :
    fderiv ℝ (ballCutoff r R) (t • e.1) v =
      -(radialWeight r R t) * inner ℝ v e.1 := by
  have hnorm : ‖t • e.1‖ = t := by
    rw [norm_smul, Real.norm_of_nonneg ht.le, mem_sphere_zero_iff_norm.mp e.2, mul_one]
  have hq := (contDiff_cutoffSq r R).differentiable (by simp)
  have he := (hq (‖t • e.1‖ ^ 2)).hasDerivAt.comp_hasFDerivAt (t • e.1)
    (hasStrictFDerivAt_norm_sq (t • e.1)).hasFDerivAt
  have hball : fderiv ℝ (ballCutoff r R) (t • e.1) =
      deriv (cutoffSq r R) (‖t • e.1‖ ^ 2) • (2 • innerSL ℝ (t • e.1)) := by
    unfold ballCutoff radialCutoff
    exact he.fderiv
  rw [hball, hnorm, radialWeight, neg_neg, deriv_radialCutoff]
  simp only [smul_apply, innerSL_apply_apply, real_inner_smul_left, smul_eq_mul]
  rw [real_inner_comm e.1 v]
  ring

/-- The radial weight is continuous. -/
theorem continuous_radialWeight (r R : ℝ) : Continuous (radialWeight r R) :=
  ((contDiff_radialCutoff r R).continuous_deriv (by simp)).neg

/-- The radial weight is nonnegative at positive radii. -/
theorem radialWeight_nonneg {r R t : ℝ} (hr : 0 ≤ r) (hrR : r < R) (ht : 0 < t) :
    0 ≤ radialWeight r R t := by
  have hAnti : Antitone (cutoffSq r R) := by
    intro a b hab
    unfold cutoffSq
    exact Real.smoothTransition.monotone (div_le_div_of_nonneg_right
      (sub_le_sub_left hab _) (sub_sq_pos hr hrR).le)
  rw [radialWeight, neg_nonneg, deriv_radialCutoff]
  exact mul_nonpos_of_nonpos_of_nonneg hAnti.deriv_nonpos
    (mul_nonneg (by norm_num) ht.le)

/-- At positive radii the weight vanishes outside the transition interval. -/
theorem radialWeight_eq_zero {r R t : ℝ} (hr : 0 ≤ r) (hrR : r < R) (ht : 0 < t)
    (h : t ∉ Icc r R) : radialWeight r R t = 0 := by
  unfold radialWeight
  have hcases : t < r ∨ R < t := by
    simp only [mem_Icc, not_and_or, not_le] at h
    exact h
  refine neg_eq_zero.mpr ?_
  rcases hcases with htr | hRt
  · have heq : radialCutoff r R =ᶠ[𝓝 t] fun _ ↦ 1 := by
      filter_upwards [Ioo_mem_nhds ht htr] with u hu
      exact radialCutoff_eq_one hu.1.le hu.2.le hrR
    rw [heq.deriv_eq, deriv_const]
  · have heq : radialCutoff r R =ᶠ[𝓝 t] fun _ ↦ 0 := by
      filter_upwards [Ioi_mem_nhds hRt] with u hu
      exact radialCutoff_eq_zero hr hrR hu.out.le
    rw [heq.deriv_eq, deriv_const]

/-- The radial weight has unit integral over its transition interval. -/
theorem intervalIntegral_radialWeight {r R : ℝ} (hr : 0 ≤ r) (hrR : r < R) :
    ∫ t in r..R, radialWeight r R t = 1 := by
  have h := contDiff_radialCutoff r R
  unfold radialWeight
  rw [intervalIntegral.integral_neg,
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t _ ↦ (h.differentiable (by simp) t).hasDerivAt)
      ((h.continuous_deriv (by simp)).intervalIntegrable _ _),
    radialCutoff_eq_one hr le_rfl hrR, radialCutoff_eq_zero hr hrR le_rfl]
  norm_num

end SpontaneousStochasticity.Yaglom.Sphere
