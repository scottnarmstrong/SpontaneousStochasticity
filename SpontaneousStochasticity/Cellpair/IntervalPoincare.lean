module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import SpontaneousStochasticity.Cellpair.Wirtinger
import Mathlib.Analysis.Calculus.FDeriv.Measurable
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.MeasureTheory.Function.L2Space

/-! # The sharp interval mean-zero inequality via even reflection -/

public section

namespace SpontaneousStochasticity.Cellpair

open MeasureTheory Set Filter
open scoped Topology Interval

private noncomputable def intervalFold (x : ℝ) : ℝ :=
  Real.pi - |x - Real.pi|

private theorem intervalFold_left {x : ℝ} (hx : x ≤ Real.pi) :
    intervalFold x = x := by
  rw [intervalFold, abs_of_nonpos (sub_nonpos.mpr hx)]
  ring

private theorem intervalFold_right {x : ℝ} (hx : Real.pi ≤ x) :
    intervalFold x = 2 * Real.pi - x := by
  rw [intervalFold, abs_of_nonneg (sub_nonneg.mpr hx)]
  ring

private theorem intervalFold_continuous : Continuous intervalFold := by
  unfold intervalFold
  fun_prop

private theorem intervalFold_lipschitz : LipschitzWith 1 intervalFold := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [NNReal.coe_one, one_mul, Real.dist_eq, Real.dist_eq]
  have h := abs_abs_sub_abs_le_abs_sub (x - Real.pi) (y - Real.pi)
  have he : intervalFold x - intervalFold y = -(|x - Real.pi| - |y - Real.pi|) := by
    unfold intervalFold
    ring
  rw [he, abs_neg]
  convert h using 2
  ring

private theorem intervalFold_mapsTo : MapsTo intervalFold [[0, 2 * Real.pi]] (Icc 0 Real.pi) := by
  intro x hx
  rw [uIcc_of_le (by positivity)] at hx
  rcases le_total x Real.pi with hl | hr
  · rw [intervalFold_left hl]
    exact ⟨hx.1, hl⟩
  · rw [intervalFold_right hr]
    exact ⟨sub_nonneg.mpr hx.2, by linarith only [hr]⟩

private theorem integral_intervalFold {g : ℝ → ℝ} (hg : Continuous g) :
    (∫ x in (0 : ℝ)..(2 * Real.pi), g (intervalFold x)) =
      2 * ∫ x in (0 : ℝ)..Real.pi, g x := by
  have hc := hg.comp intervalFold_continuous
  have hlint : IntervalIntegrable (fun x => g (intervalFold x)) volume 0 Real.pi :=
    hc.intervalIntegrable _ _
  have hrint : IntervalIntegrable (fun x => g (intervalFold x)) volume Real.pi (2 * Real.pi) :=
    hc.intervalIntegrable _ _
  rw [← intervalIntegral.integral_add_adjacent_intervals hlint hrint]
  have hl : (∫ x in (0 : ℝ)..Real.pi, g (intervalFold x)) = ∫ x in (0 : ℝ)..Real.pi, g x := by
    apply intervalIntegral.integral_congr
    intro x hx
    rw [uIcc_of_le Real.pi_pos.le] at hx
    exact congrArg g (intervalFold_left hx.2)
  have hr : (∫ x in Real.pi..(2 * Real.pi), g (intervalFold x)) =
      ∫ x in (0 : ℝ)..Real.pi, g x := by
    calc
      _ = ∫ x in Real.pi..(2 * Real.pi), g (2 * Real.pi - x) := by
        apply intervalIntegral.integral_congr
        intro x hx
        rw [uIcc_of_le (by linarith only [Real.pi_pos])] at hx
        exact congrArg g (intervalFold_right hx.1)
      _ = _ := by
        rw [intervalIntegral.integral_comp_sub_left]
        congr 1 <;> ring
  rw [hl, hr]
  ring

private theorem intervalFold_deriv_sq_ae {f : ℝ → ℝ} (hf : Differentiable ℝ f) :
    (fun x => deriv (f ∘ intervalFold) x ^ 2) =ᵐ[(volume : Measure ℝ)]
      fun x => deriv f (intervalFold x) ^ 2 := by
  filter_upwards [(volume : Measure ℝ).ae_ne Real.pi] with x hx
  rcases lt_or_gt_of_ne hx with hl | hr
  · have heq : f ∘ intervalFold =ᶠ[𝓝 x] f := by
      filter_upwards [gt_mem_nhds hl] with y hy
      exact congrArg f (intervalFold_left hy.le)
    rw [heq.deriv_eq, intervalFold_left hl.le]
  · have heq : f ∘ intervalFold =ᶠ[𝓝 x] (fun y => f (2 * Real.pi - y)) := by
      filter_upwards [lt_mem_nhds hr] with y hy
      exact congrArg f (intervalFold_right hy.le)
    have hlin : HasDerivAt (fun y : ℝ => 2 * Real.pi - y) (-1) x := by
      have h := (hasDerivAt_const x (2 * Real.pi)).sub (hasDerivAt_id x)
      rw [zero_sub] at h
      exact h
    have hd : deriv (fun y => f (2 * Real.pi - y)) x =
        deriv f (2 * Real.pi - x) * (-1) := ((hf _).hasDerivAt.comp x hlin).deriv
    rw [heq.deriv_eq, hd, intervalFold_right hr.le, mul_neg_one, neg_sq]

private theorem intervalPoincare_pi {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f) :
    (∫ x in (0 : ℝ)..Real.pi,
      (f x - Real.pi⁻¹ * ∫ t in (0 : ℝ)..Real.pi, f t) ^ 2) ≤
      ∫ x in (0 : ℝ)..Real.pi, deriv f x ^ 2 := by
  let w := f ∘ intervalFold
  have he : w (2 * Real.pi) = w 0 := by
    change f (intervalFold (2 * Real.pi)) = f (intervalFold 0)
    rw [intervalFold_right (by linarith only [Real.pi_pos]),
      intervalFold_left Real.pi_pos.le, sub_self]
  obtain ⟨K, hK⟩ := hf.contDiffOn.exists_lipschitzOnWith
    (by decide : (1 : WithTop ℕ∞) ≠ 0) (convex_Icc 0 Real.pi) isCompact_Icc
  have hac : AbsolutelyContinuousOnInterval w 0 (2 * Real.pi) :=
    hK.comp_absolutelyContinuousOnInterval intervalFold_mapsTo
      intervalFold_lipschitz.lipschitzOnWith.absolutelyContinuousOnInterval
  have hderiv := intervalFold_deriv_sq_ae (hf.differentiable (by decide))
  have hdcont : Continuous fun x => deriv f (intervalFold x) ^ 2 :=
    (((hf.continuous_deriv_one).comp intervalFold_continuous).pow 2)
  have hint : IntegrableOn (fun x => deriv f (intervalFold x) ^ 2) (Icc 0 (2 * Real.pi)) :=
    hdcont.continuousOn.integrableOn_compact isCompact_Icc
  have hderivLp : MemLp (deriv w) 2 (volume.restrict (Icc 0 (2 * Real.pi))) :=
    (memLp_two_iff_integrable_sq (measurable_deriv w).aestronglyMeasurable).mpr
      (hint.congr (ae_restrict_of_ae hderiv.symm))
  have hp := cellpair_wirtinger_of_endpoints_eq w he hac hderivLp
  have hmean : (1 / (2 * Real.pi)) * (∫ x in (0 : ℝ)..(2 * Real.pi), w x) =
      Real.pi⁻¹ * ∫ x in (0 : ℝ)..Real.pi, f x := by
    change (1 / (2 * Real.pi)) * (∫ x in (0 : ℝ)..(2 * Real.pi), f (intervalFold x)) = _
    rw [integral_intervalFold hf.continuous]
    field_simp [Real.pi_ne_zero]
  have hl (c : ℝ) : (∫ x in (0 : ℝ)..(2 * Real.pi), (w x - c) ^ 2) =
      2 * ∫ x in (0 : ℝ)..Real.pi, (f x - c) ^ 2 :=
    integral_intervalFold ((hf.continuous.sub continuous_const).pow 2)
  have hright : (∫ x in (0 : ℝ)..(2 * Real.pi), deriv w x ^ 2) =
      2 * ∫ x in (0 : ℝ)..Real.pi, deriv f x ^ 2 :=
    (intervalIntegral.integral_congr_ae (hderiv.mono fun _ hx _ => hx)).trans
      (integral_intervalFold ((hf.continuous_deriv_one).pow 2))
  rw [hmean, hl, hright] at hp
  linarith only [hp]

/-- The sharp one-dimensional mean-subtraction bound, in squared form,
on an interval of length `r`. -/
theorem cellpair_interval_poincare_sq {a r : ℝ} (hr : 0 < r)
    {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f) :
    (∫ x in a..(a + r), (f x - r⁻¹ * ∫ t in a..(a + r), f t) ^ 2) ≤
      (r / Real.pi) ^ 2 * ∫ x in a..(a + r), deriv f x ^ 2 := by
  let c := r / Real.pi
  have hc : 0 < c := div_pos hr Real.pi_pos
  let g (t : ℝ) := f (c * t + a)
  have hlinCD : ContDiff ℝ 1 (fun t : ℝ => c * t + a) := by fun_prop
  have hg : ContDiff ℝ 1 g := hf.comp hlinCD
  have hsub (h : ℝ → ℝ) :
      (∫ t in (0 : ℝ)..Real.pi, h (c * t + a)) =
        c⁻¹ * ∫ x in a..(a + r), h x := by
    rw [intervalIntegral.integral_comp_mul_add _ hc.ne', smul_eq_mul, mul_zero, zero_add]
    have hcp : c * Real.pi = r := div_mul_cancel₀ _ Real.pi_ne_zero
    rw [hcp, add_comm r a]
  have hmean : Real.pi⁻¹ * (∫ x in (0 : ℝ)..Real.pi, g x) =
      r⁻¹ * ∫ x in a..(a + r), f x := by
    change Real.pi⁻¹ * (∫ x in (0 : ℝ)..Real.pi, f (c * x + a)) = _
    rw [hsub]
    dsimp only [c]
    field_simp [Real.pi_ne_zero, hr.ne']
  have hd (t : ℝ) : deriv g t = c * deriv f (c * t + a) := by
    have hlin : HasDerivAt (fun x : ℝ => c * x + a) c t := by
      have h := ((hasDerivAt_id t).const_mul c).add_const a
      rw [mul_one] at h
      exact h
    exact (((hf.differentiable (by decide)) _).hasDerivAt.comp t hlin).deriv.trans (mul_comm _ _)
  have hl : (∫ t in (0 : ℝ)..Real.pi, (g t - r⁻¹ * ∫ x in a..(a + r), f x) ^ 2) =
      c⁻¹ * ∫ t in a..(a + r), (f t - r⁻¹ * ∫ x in a..(a + r), f x) ^ 2 :=
    hsub (fun t => (f t - r⁻¹ * ∫ x in a..(a + r), f x) ^ 2)
  have hright : (∫ t in (0 : ℝ)..Real.pi, deriv g t ^ 2) =
      c ^ 2 * (c⁻¹ * ∫ x in a..(a + r), deriv f x ^ 2) := by
    simp_rw [hd, mul_pow]
    rw [intervalIntegral.integral_const_mul, hsub (fun x => deriv f x ^ 2)]
  have hp := intervalPoincare_pi hg
  rw [hmean, hl, hright, mul_left_comm (c ^ 2)] at hp
  exact (mul_le_mul_iff_right₀ (inv_pos.mpr hc)).mp hp

end SpontaneousStochasticity.Cellpair
