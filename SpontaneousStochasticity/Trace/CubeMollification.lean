module

public import SpontaneousStochasticity.Trace.SmoothingKernel
public import Homogenization.Sobolev.Foundations.AxisCube
public import Mathlib.Topology.MetricSpace.Holder
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Group.MeasurableEquiv

/-!
# Interior mollification with variable radius

The kernel has unit mass when its support is contained in the domain.
Subtracting the value at the center in the derivative integral gives the
Hölder gain in the radius.
-/

public section

namespace SpontaneousStochasticity.Trace

open Homogenization Set MeasureTheory Filter
open scoped ENNReal NNReal Topology

variable {d : ℕ}

/-- Interior averaging at the prescribed radius. -/
@[expose] noncomputable def traceMollify (Q : Set (Vec d)) (s f : Vec d → ℝ)
    (x : Vec d) : ℝ :=
  ∫ y in Q, traceSmoothingKernel s x y * f y

private theorem trace_kernel_integral_one {Q : Set (Vec d)} {s : Vec d → ℝ}
    {x : Vec d} (hs : 0 < s x) (hball : Metric.closedBall x (s x) ⊆ Q) :
    ∫ y in Q, traceSmoothingKernel s x y = 1 := by
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero
    (fun y hy => traceSmoothingKernel_eq_zero_of_notMem hs (fun hb => hy (hball hb)))]
  let e : Vec d ≃ᵐ Vec d := (MeasurableEquiv.neg (Vec d)).trans (MeasurableEquiv.addLeft x)
  have he : MeasurePreserving e volume volume := by
    change MeasurePreserving (fun y : Vec d => x + -y) volume volume
    simpa only [sub_eq_add_neg] using
      (volume : Measure (Vec d)).measurePreserving_sub_left x
  calc
    _ = ∫ y : Vec d, scaledConvexApproxKernel unitConvexApproxKernel (s x) y :=
      he.integral_comp' _
    _ = 1 := integral_scaledConvexApproxKernel isConvexApproxKernel_unitConvexApproxKernel hs

private theorem trace_kernel_continuous_in_y (s : Vec d → ℝ) (x : Vec d) :
    Continuous (traceSmoothingKernel s x) :=
  (continuous_scaledConvexApproxKernel isConvexApproxKernel_unitConvexApproxKernel.continuous
    (s x)).comp (continuous_const.sub continuous_id)

private theorem trace_kernel_derivative_continuous_in_y {s : Vec d → ℝ} (hs : ContDiff ℝ 1 s)
    {x : Vec d} (hx : 0 < s x) :
    Continuous (fun y => fderiv ℝ (traceSmoothingKernel s · y) x) := by
  let p : Vec d → Vec d × Vec d := fun y => (x, y)
  let H : Vec d × Vec d → Vec d →L[ℝ] ℝ :=
    fun z => fderiv ℝ (traceSmoothingKernel s · z.2) z.1
  have hp : Continuous p := continuous_const.prodMk continuous_id
  have hm : MapsTo p univ {p | 0 < s p.1} := fun _ _ => hx
  have hH : ContinuousOn H {p | 0 < s p.1} := continuousOn_fderiv_traceSmoothingKernel hs
  have h : ContinuousOn (H ∘ p) univ := hH.comp hp.continuousOn hm
  exact continuousOn_univ.mp h

private theorem trace_mollify_derivative_integrand {Q : Set (Vec d)}
    (hQ : IsOpenBoundedConvexDomain Q) {s f : Vec d → ℝ}
    (hs : ContDiff ℝ 1 s) (hf : ContinuousOn f (closure Q)) {x : Vec d} (hx : 0 < s x) :
    IntegrableOn (fun y => f y • fderiv ℝ (traceSmoothingKernel s · y) x) Q :=
  (hf.smul (trace_kernel_derivative_continuous_in_y hs hx).continuousOn).integrableOn_compact
    hQ.isBoundedDomain.isBounded.isCompact_closure |>.mono_set subset_closure

/-- Differentiate the kernel in the center while keeping the input data
fixed. This only uses continuity of the input on the closed domain. -/
theorem hasFDerivAt_traceMollify {Q : Set (Vec d)} (hQ : IsOpenBoundedConvexDomain Q)
    {s f : Vec d → ℝ} (hs : ContDiff ℝ 1 s) (hf : ContinuousOn f (closure Q))
    {x : Vec d} (hx : 0 < s x) :
    HasFDerivAt (traceMollify Q s f)
      (∫ y in Q, f y • fderiv ℝ (traceSmoothingKernel s · y) x) x := by
  let μ : Measure (Vec d) := volume.restrict Q
  let : IsFiniteMeasure μ := hQ.isFiniteMeasure_restrict_volume
  have hn : {u : Vec d | 0 < s u} ∈ 𝓝 x :=
    (isOpen_lt continuous_const hs.continuous).mem_nhds hx
  obtain ⟨ε, hε, hsub⟩ := Metric.mem_nhds_iff.mp hn
  let S := Metric.closedBall x (ε / 2)
  have hS : S ⊆ {u : Vec d | 0 < s u} :=
    (Metric.closedBall_subset_ball (half_lt_self hε)).trans hsub
  have hSc : IsCompact S := isCompact_closedBall ..
  have hQc := hQ.isBoundedDomain.isBounded.isCompact_closure
  have hGc : ContinuousOn (fun p : Vec d × Vec d =>
      f p.2 • fderiv ℝ (traceSmoothingKernel s · p.2) p.1) (S ×ˢ closure Q) :=
    (hf.comp continuous_snd.continuousOn (fun _ hp => hp.2)).smul
      ((continuousOn_fderiv_traceSmoothingKernel hs).mono (fun _ hp => hS hp.1))
  obtain ⟨M, hM⟩ := (hSc.prod hQc).exists_bound_of_continuousOn hGc
  refine hasFDerivAt_integral_of_dominated_of_fderiv_le
    (F := fun u y => traceSmoothingKernel s u y * f y)
    (F' := fun u y => f y • fderiv ℝ (traceSmoothingKernel s · y) u)
    (bound := fun _ => M) (Metric.closedBall_mem_nhds _ (half_pos hε)) ?_ ?_ ?_ ?_
    (integrable_const _) ?_
  · exact Eventually.of_forall fun u =>
      (((trace_kernel_continuous_in_y s u).continuousOn.mul hf).mono
        subset_closure).aestronglyMeasurable hQ.isOpen.measurableSet
  · exact ((trace_kernel_continuous_in_y s x).continuousOn.mul hf).integrableOn_compact
      hQc |>.mono_set subset_closure
  · exact (trace_mollify_derivative_integrand hQ hs hf hx).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem hQ.isOpen.measurableSet] with y hy u hu
    exact hM (u, y) ⟨hu, subset_closure hy⟩
  · exact Eventually.of_forall fun y u hu =>
      (differentiableAt_traceSmoothingKernel hs (hS hu) y).hasFDerivAt.mul_const (f y)

private theorem trace_mollify_sub {Q : Set (Vec d)} (hQ : IsOpenBoundedConvexDomain Q)
    {s f : Vec d → ℝ} (hf : ContinuousOn f (closure Q)) {c : ℝ} {x : Vec d}
    (hs : 0 < s x) (hball : Metric.closedBall x (s x) ⊆ Q) :
    traceMollify Q s f x - c = traceMollify Q s (fun y => f y - c) x := by
  have hQc := hQ.isBoundedDomain.isBounded.isCompact_closure
  have hK := trace_kernel_continuous_in_y s x
  unfold traceMollify
  simp_rw [mul_sub]
  have h1 : IntegrableOn (fun y => traceSmoothingKernel s x y * f y) Q :=
    (hK.continuousOn.mul hf).integrableOn_compact hQc |>.mono_set subset_closure
  have h2 : IntegrableOn (fun y => traceSmoothingKernel s x y * c) Q :=
    (hK.mul continuous_const).continuousOn.integrableOn_compact hQc |>.mono_set subset_closure
  rw [integral_sub h1 h2, integral_mul_const, trace_kernel_integral_one hs hball, one_mul]

/-- At each interior point the smoothing error is controlled by the modulus
of continuity at the smoothing radius. -/
theorem norm_traceMollify_sub_le {Q : Set (Vec d)} (hQ : IsOpenBoundedConvexDomain Q)
    {s f : Vec d → ℝ} {K α : ℝ≥0} (hf : HolderOnWith K α f (closure Q))
    (hα : 0 < α) {x : Vec d} (hx : x ∈ Q) (hs : 0 < s x)
    (hball : Metric.closedBall x (s x) ⊆ Q) :
    ‖traceMollify Q s f x - f x‖ ≤ (K : ℝ) * s x ^ (α : ℝ) := by
  rw [trace_mollify_sub hQ (hf.continuousOn hα) hs hball]
  unfold traceMollify
  let c := (K : ℝ) * s x ^ (α : ℝ)
  have hKi : IntegrableOn (fun y => traceSmoothingKernel s x y * c) Q :=
    ((trace_kernel_continuous_in_y s x).mul continuous_const).continuousOn.integrableOn_compact
      hQ.isBoundedDomain.isBounded.isCompact_closure |>.mono_set subset_closure
  calc
    _ ≤ ∫ y in Q, traceSmoothingKernel s x y * c := by
      refine norm_integral_le_of_norm_le hKi ?_
      filter_upwards [ae_restrict_mem hQ.isOpen.measurableSet] with y hy
      by_cases hyb : y ∈ Metric.closedBall x (s x)
      · rw [norm_mul, Real.norm_of_nonneg (traceSmoothingKernel_nonneg s hs y), ← dist_eq_norm]
        exact mul_le_mul_of_nonneg_left
          (hf.dist_le_of_le (subset_closure hy) (subset_closure hx) hyb)
          (traceSmoothingKernel_nonneg s hs y)
      · rw [traceSmoothingKernel_eq_zero_of_notMem hs hyb, zero_mul, zero_mul, norm_zero]
    _ = _ := by rw [integral_mul_const, trace_kernel_integral_one hs hball, one_mul]

private theorem trace_mollify_fderiv_sub {Q : Set (Vec d)} (hQ : IsOpenBoundedConvexDomain Q)
    {s f : Vec d → ℝ} (hs : ContDiff ℝ 1 s) (hf : ContinuousOn f (closure Q))
    {x : Vec d} (hx : x ∈ Q) (hsx : ∀ u ∈ Q, 0 < s u)
    (hball : ∀ u ∈ Q, Metric.closedBall u (s u) ⊆ Q) :
    fderiv ℝ (traceMollify Q s f) x =
      ∫ y in Q, (f y - f x) • fderiv ℝ (traceSmoothingKernel s · y) x := by
  have hEq : traceMollify Q s (fun y => f y - f x) =ᶠ[𝓝 x]
      fun u => traceMollify Q s f u - f x := by
    filter_upwards [hQ.isOpen.eventually_mem hx] with u hu
    exact (trace_mollify_sub hQ hf (hsx u hu) (hball u hu)).symm
  rw [← fderiv_sub_const (f := traceMollify Q s f) (x := x) (c := f x),
    ← hEq.fderiv_eq]
  exact (hasFDerivAt_traceMollify hQ hs
    (show ContinuousOn (fun y => f y - f x) (closure Q) from hf.sub continuousOn_const)
    (hsx x hx)).fderiv

/-- A Hölder modulus improves the derivative bound by the radius to the
power of the Hölder exponent. -/
theorem norm_fderiv_traceMollify_le {Q : Set (Vec d)} (hQ : IsOpenBoundedConvexDomain Q)
    {s f : Vec d → ℝ} {K α : ℝ≥0} (hf : HolderOnWith K α f (closure Q))
    (hα : 0 < α) (hs : ContDiff ℝ 1 s)
    (hsx : ∀ u ∈ Q, 0 < s u) (hball : ∀ u ∈ Q, Metric.closedBall u (s u) ⊆ Q)
    {B D : ℝ}
    (hker : ∀ x ∈ Q, ∀ y, ‖fderiv ℝ (traceSmoothingKernel s · y) x‖ ≤
      B * (1 + D) * (s x ^ (d + 1))⁻¹)
    {x : Vec d} (hx : x ∈ Q) :
    ‖fderiv ℝ (traceMollify Q s f) x‖ ≤
      (2 : ℝ) ^ d * B * (1 + D) * (K : ℝ) * s x ^ ((α : ℝ) - 1) := by
  have ha := hsx x hx
  let T := Metric.closedBall x (s x)
  have hvol : (volume : Measure (Vec d)).real T = (2 * s x) ^ d := by
    rw [Measure.real, Real.volume_pi_closedBall x ha.le, Fintype.card_fin,
      ENNReal.toReal_ofReal (by positivity)]
  have hfinite : (volume : Measure (Vec d)) T < ⊤ := (isCompact_closedBall x _).measure_lt_top
  let F (y : Vec d) := (f y - f x) • fderiv ℝ (traceSmoothingKernel s · y) x
  have hout : ∀ y ∉ T, F y = 0 := by
    intro y hy
    dsimp [F]
    rw [fderiv_traceSmoothingKernel_eq_zero_of_notMem
      (hs.differentiable one_ne_zero x) ha hy, smul_zero]
  rw [trace_mollify_fderiv_sub hQ hs (hf.continuousOn hα) hx hsx hball]
  change ‖∫ y in Q, F y‖ ≤ _
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero
    (fun y hy => hout y (fun ht => hy (hball x hx ht))),
    ← setIntegral_eq_integral_of_forall_compl_eq_zero hout]
  calc
      _ ≤ ((K : ℝ) * s x ^ (α : ℝ) *
          (B * (1 + D) * (s x ^ (d + 1))⁻¹)) * volume.real T := by
        apply norm_setIntegral_le_of_norm_le_const hfinite
        intro y hy
        dsimp [F]
        rw [norm_smul, ← dist_eq_norm]
        exact mul_le_mul (hf.dist_le_of_le (subset_closure (hball x hx hy))
          (subset_closure hx) hy) (hker x hx y) (norm_nonneg _)
          (mul_nonneg K.coe_nonneg (Real.rpow_nonneg ha.le _))
      _ = _ := by
        rw [hvol, mul_pow, pow_succ, Real.rpow_sub ha, Real.rpow_one]
        field_simp

end SpontaneousStochasticity.Trace
