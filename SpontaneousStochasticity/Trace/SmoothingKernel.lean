module

public import Homogenization.Sobolev.W1p.ConvexApproxSmoothing.Kernel
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Differentiating a variable-radius smoothing kernel

The center derivative acts on both the displacement and the radius.
Its size is bounded by the inverse radius times the usual kernel
normalization, and it has the same spatial support as the kernel.
-/

public section

namespace SpontaneousStochasticity.Trace

open Homogenization Set
open scoped Topology

variable {d : ℕ}

/-- The normalized kernel at center `x` with radius `s x`, evaluated at `y`. -/
@[expose] noncomputable def traceSmoothingKernel (s : Vec d → ℝ) (x y : Vec d) : ℝ :=
  scaledConvexApproxKernel unitConvexApproxKernel (s x) (x - y)

theorem traceSmoothingKernel_nonneg (s : Vec d → ℝ) {x : Vec d}
    (hs : 0 < s x) (y : Vec d) : 0 ≤ traceSmoothingKernel s x y :=
  scaledConvexApproxKernel_nonneg isConvexApproxKernel_unitConvexApproxKernel hs _

private theorem trace_unitKernel_smooth : ContDiff ℝ (⊤ : ℕ∞)
    (unitConvexApproxKernel (d := d)) :=
  isConvexApproxKernel_unitConvexApproxKernel.smooth

private theorem trace_kernel_outside {s : Vec d → ℝ} {x y : Vec d}
    (hs : 0 < s x) (hxy : y ∉ Metric.closedBall x (s x)) :
    (s x)⁻¹ • (x - y) ∉ tsupport (unitConvexApproxKernel (d := d)) := by
  intro h
  have hh := isConvexApproxKernel_unitConvexApproxKernel.support_subset_closedBall h
  rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr hs), inv_mul_le_iff₀ hs, mul_one, ← dist_eq_norm, dist_comm] at hh
  exact hxy hh

theorem traceSmoothingKernel_eq_zero_of_notMem {s : Vec d → ℝ} {x y : Vec d}
    (hs : 0 < s x) (hxy : y ∉ Metric.closedBall x (s x)) :
    traceSmoothingKernel s x y = 0 := by
  rw [traceSmoothingKernel, scaledConvexApproxKernel,
    image_eq_zero_of_notMem_tsupport (trace_kernel_outside hs hxy), mul_zero]

theorem contDiffOn_traceSmoothingKernel {s : Vec d → ℝ} (hs : ContDiff ℝ 1 s) :
    ContDiffOn ℝ 1 (fun p : Vec d × Vec d => traceSmoothingKernel s p.1 p.2)
      {p | 0 < s p.1} := by
  unfold traceSmoothingKernel scaledConvexApproxKernel
  have hsf : ContDiffOn ℝ 1 (fun p : Vec d × Vec d => s p.1) {p | 0 < s p.1} :=
    (hs.comp contDiff_fst).contDiffOn
  have hi := hsf.inv fun p hp => (show 0 < s p.1 from hp).ne'
  have hip := (hsf.pow d).inv fun p hp => pow_ne_zero _ (show 0 < s p.1 from hp).ne'
  have hxy : ContDiff ℝ 1 (fun p : Vec d × Vec d => p.1 - p.2) :=
    contDiff_fst.sub contDiff_snd
  exact hip.mul ((trace_unitKernel_smooth.of_le (by norm_num)).contDiffOn.comp
    (hi.smul hxy.contDiffOn) (mapsTo_univ _ _))

/-- The derivative in the center varies continuously in the center and the
integration variable where the radius is positive. -/
theorem continuousOn_fderiv_traceSmoothingKernel {s : Vec d → ℝ} (hs : ContDiff ℝ 1 s) :
    ContinuousOn (fun p : Vec d × Vec d => fderiv ℝ (traceSmoothingKernel s · p.2) p.1)
      {p | 0 < s p.1} := by
  let U := {p : Vec d × Vec d | 0 < s p.1}
  have hU : IsOpen U := isOpen_lt continuous_const (hs.continuous.comp continuous_fst)
  let F : Vec d × Vec d → ℝ := fun p => traceSmoothingKernel s p.1 p.2
  have hF : ContDiffOn ℝ 1 F U := contDiffOn_traceSmoothingKernel hs
  have hcont : ContinuousOn (fderiv ℝ F) U := by
    refine (hF.continuousOn_fderivWithin hU.uniqueDiffOn le_rfl).congr ?_
    intro p hp
    exact (fderivWithin_eq_fderiv (hU.uniqueDiffWithinAt hp)
      ((hF p hp).contDiffAt (hU.mem_nhds hp) |>.differentiableAt one_ne_zero)).symm
  have hcomp := hcont.clm_comp (f := fun _ => ContinuousLinearMap.inl ℝ (Vec d) (Vec d))
    continuousOn_const
  refine hcomp.congr fun p hp => ?_
  have hFd :=
    ((hF p hp).contDiffAt (hU.mem_nhds hp)).differentiableAt one_ne_zero
  have hmap : HasFDerivAt (fun x : Vec d => (x, p.2))
      (ContinuousLinearMap.inl ℝ (Vec d) (Vec d)) p.1 := by
    exact (hasFDerivAt_id p.1).prodMk (hasFDerivAt_const p.2 p.1)
  exact (hFd.hasFDerivAt.comp p.1 hmap).fderiv

theorem differentiableAt_traceSmoothingKernel {s : Vec d → ℝ} (hs : ContDiff ℝ 1 s)
    {x : Vec d} (hx : 0 < s x) (y : Vec d) :
    DifferentiableAt ℝ (traceSmoothingKernel s · y) x := by
  have hs' := hs.differentiable one_ne_zero x
  have hc := (hs'.pow d).inv (pow_ne_zero _ hx.ne')
  have hw := (hs'.inv hx.ne').smul ((differentiableAt_id).sub_const y)
  exact hc.mul ((trace_unitKernel_smooth.differentiable (by simp) _).comp x hw)

private theorem trace_kernel_derivative_apply {s : Vec d → ℝ} {x y : Vec d}
    (hs : DifferentiableAt ℝ s x) (hx : 0 < s x) (v : Vec d) :
    fderiv ℝ (traceSmoothingKernel s · y) x v =
      (s x ^ d)⁻¹ *
        (fderiv ℝ (unitConvexApproxKernel (d := d)) ((s x)⁻¹ • (x - y))
          ((s x)⁻¹ • v + (-(s x)⁻¹ ^ 2 * fderiv ℝ s x v) • (x - y))) +
      (-(s x ^ d)⁻¹ ^ 2 * ((d : ℝ) * s x ^ (d - 1) * fderiv ℝ s x v)) *
        unitConvexApproxKernel ((s x)⁻¹ • (x - y)) := by
  have h := hs.hasFDerivAt
  have hp := (hasFDerivAt_inv (pow_ne_zero d hx.ne')).comp x (h.pow d)
  have hw := ((hasFDerivAt_inv hx.ne').comp x h).smul ((hasFDerivAt_id x).sub_const y)
  have hρ := (trace_unitKernel_smooth.differentiable (by simp) _).hasFDerivAt.comp x hw
  change fderiv ℝ (fun x => (s x ^ d)⁻¹ *
    unitConvexApproxKernel ((s x)⁻¹ • (x - y))) x v = _
  refine (congrArg (fun L : Vec d →L[ℝ] ℝ => L v) (hp.mul hρ).fderiv).trans ?_
  simp only [add_apply, smul_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.id_apply, ContinuousLinearMap.toSpanSingleton_apply,
    smul_eq_mul, nsmul_eq_mul, ← inv_pow, Function.comp_apply, id_eq]
  congr 1
  · congr 2
    ring
  · have hh : (((fun a : ℝ => a⁻¹) ∘ s • fun x => x - y) x) =
        (s x)⁻¹ • (x - y) := rfl
    rw [hh]
    ring

theorem fderiv_traceSmoothingKernel_eq_zero_of_notMem {s : Vec d → ℝ} {x y : Vec d}
    (hs : DifferentiableAt ℝ s x) (hx : 0 < s x)
    (hxy : y ∉ Metric.closedBall x (s x)) :
    fderiv ℝ (traceSmoothingKernel s · y) x = 0 := by
  ext v
  have hout := trace_kernel_outside hx hxy
  rw [trace_kernel_derivative_apply hs hx v, image_eq_zero_of_notMem_tsupport hout,
    fderiv_of_notMem_tsupport ℝ hout, zero_apply,
    mul_zero, mul_zero, add_zero, zero_apply]

private theorem trace_unitKernel_bounds (d : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ (∀ x : Vec d, ‖unitConvexApproxKernel x‖ ≤ B) ∧
      ∀ x : Vec d, ‖fderiv ℝ unitConvexApproxKernel x‖ ≤ B := by
  have hρ : IsConvexApproxKernel (unitConvexApproxKernel (d := d)) :=
    isConvexApproxKernel_unitConvexApproxKernel
  have hcont : Continuous (fderiv ℝ (unitConvexApproxKernel (d := d))) :=
    hρ.smooth.continuous_fderiv (by simp)
  obtain ⟨B, hB⟩ := hρ.compactSupport.exists_bound_of_continuous hρ.continuous
  obtain ⟨D, hD⟩ := (hρ.compactSupport.fderiv (𝕜 := ℝ)).exists_bound_of_continuous hcont
  exact ⟨max 0 (max B D), le_max_left ..,
    fun x => (hB x).trans ((le_max_left B D).trans (le_max_right ..)),
    fun x => (hD x).trans ((le_max_right B D).trans (le_max_right ..))⟩

/-- Uniform derivative bound with the dimension-dependent normalization.
The dependence on the radius derivative is explicit. -/
theorem exists_traceSmoothingKernel_derivative_bound (d : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (s : Vec d → ℝ) {x : Vec d},
      DifferentiableAt ℝ s x → 0 < s x → ∀ y : Vec d,
      ‖fderiv ℝ (traceSmoothingKernel s · y) x‖ ≤
        B * (1 + ‖fderiv ℝ s x‖) * (s x ^ (d + 1))⁻¹ := by
  obtain ⟨B, hB, hval, hgrad⟩ := trace_unitKernel_bounds d
  refine ⟨(d + 1) * B, by positivity, ?_⟩
  intro s x hs hx y
  by_cases hy : y ∈ Metric.closedBall x (s x)
  · apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
    intro v
    let a := s x
    have ha : 0 < a := hx
    let w := a⁻¹ • (x - y)
    let L := fderiv ℝ s x
    have hxy : ‖x - y‖ ≤ a := by
      rwa [Metric.mem_closedBall, dist_comm, dist_eq_norm] at hy
    have hLv := L.le_opNorm v
    have hsub :
        ‖a⁻¹ • v + (-(a⁻¹) ^ 2 * L v) • (x - y)‖ ≤
          a⁻¹ * (1 + ‖L‖) * ‖v‖ := by
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_pos (inv_pos.mpr ha), abs_mul, abs_neg, abs_of_nonneg (sq_nonneg _)]
      have hs := mul_le_mul hLv hxy (norm_nonneg _) (by positivity : 0 ≤ ‖L‖ * ‖v‖)
      rw [← Real.norm_eq_abs]
      calc
        _ ≤ a⁻¹ * ‖v‖ + (a⁻¹) ^ 2 * ((‖L‖ * ‖v‖) * a) := by
          rw [mul_assoc]
          exact add_le_add_right (mul_le_mul_of_nonneg_left hs (sq_nonneg _)) _
        _ = _ := by field_simp
    have hfirst :
        ‖(a ^ d)⁻¹ * fderiv ℝ (unitConvexApproxKernel (d := d)) w
            (a⁻¹ • v + (-(a⁻¹) ^ 2 * L v) • (x - y))‖ ≤
          (a ^ (d + 1))⁻¹ * B * (1 + ‖L‖) * ‖v‖ := by
      rw [norm_mul, Real.norm_eq_abs, abs_of_pos (by positivity : (0 : ℝ) < (a ^ d)⁻¹)]
      calc
        _ ≤ (a ^ d)⁻¹ * (B * (a⁻¹ * (1 + ‖L‖) * ‖v‖)) :=
          mul_le_mul_of_nonneg_left
            (((fderiv ℝ unitConvexApproxKernel w).le_opNorm _).trans
              (mul_le_mul (hgrad w) hsub (norm_nonneg _) hB)) (by positivity)
        _ = _ := by rw [pow_succ, mul_inv]; ring
    have hpow : (a ^ d)⁻¹ ^ 2 * ((d : ℝ) * a ^ (d - 1)) =
        (a ^ (d + 1))⁻¹ * d := by
      cases d with
      | zero => simp
      | succ n =>
        rw [Nat.succ_sub_one, pow_succ a (n + 1), pow_succ a n]
        field_simp
    have hsecond :
        ‖(-(a ^ d)⁻¹ ^ 2 * ((d : ℝ) * a ^ (d - 1) * L v)) *
            unitConvexApproxKernel w‖ ≤
          (a ^ (d + 1))⁻¹ * d * ‖L‖ * ‖v‖ * B := by
      rw [show -(a ^ d)⁻¹ ^ 2 * ((d : ℝ) * a ^ (d - 1) * L v) =
          -((a ^ d)⁻¹ ^ 2 * ((d : ℝ) * a ^ (d - 1))) * L v by ring, hpow]
      simp only [norm_mul, norm_neg]
      rw [Real.norm_of_nonneg (by positivity : 0 ≤ (a ^ (d + 1))⁻¹),
        Real.norm_of_nonneg (Nat.cast_nonneg d)]
      rw [mul_assoc ((a ^ (d + 1))⁻¹ * (d : ℝ)) ‖L‖ ‖v‖]
      exact mul_le_mul (mul_le_mul_of_nonneg_left hLv (by positivity)) (hval w)
        (norm_nonneg _) (by positivity)
    rw [trace_kernel_derivative_apply hs hx v]
    refine (norm_add_le _ _).trans ((add_le_add hfirst hsecond).trans ?_)
    have hle : (d : ℝ) * ‖L‖ ≤ (d : ℝ) * (1 + ‖L‖) :=
      mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) (Nat.cast_nonneg _)
    have hmul := mul_le_mul_of_nonneg_right hle
      (show 0 ≤ (a ^ (d + 1))⁻¹ * ‖v‖ * B by positivity)
    change _ ≤ (↑d + 1) * B * (1 + ‖L‖) * (a ^ (d + 1))⁻¹ * ‖v‖
    linarith only [hmul]
  · rw [fderiv_traceSmoothingKernel_eq_zero_of_notMem hs hx hy, norm_zero]
    positivity

end SpontaneousStochasticity.Trace
