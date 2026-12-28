module

public import SpontaneousStochasticity.Statements.Defs.OpenCube
public import Homogenization.Sobolev.H1.Definitions
public import Mathlib.Topology.MetricSpace.Holder
import SpontaneousStochasticity.Trace.CubeMollification
import SpontaneousStochasticity.Trace.CubeSmoothingScale
import SpontaneousStochasticity.Trace.Density
import SpontaneousStochasticity.Trace.ZeroBoundary
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Homogenization.Sobolev.H1.Algebra.H1Function
import Mathlib.MeasureTheory.Function.L2Space

/-!
# Energy-bounded lifting of Hölder cube traces

Mollify inside the cube at a smooth radius that vanishes on the faces.
An exponent greater than one half makes the squared gradient integrable.
The continuous difference from the original Sobolev function then belongs
to the zero-trace space used for testing.
-/

public section

namespace SpontaneousStochasticity.Trace

open Homogenization Set MeasureTheory Filter
open scoped ENNReal NNReal Topology

variable {d : ℕ}

private theorem trace_hasWeakGradient_of_differentiableOn {Q : Set (Vec d)}
    {g : Vec d → ℝ} (hd : ∀ x ∈ Q, DifferentiableAt ℝ g x) (hg : MemL2On Q g)
    (hD : GradMemL2On Q (fun x i => fderiv ℝ g x (basisVec i))) :
    HasWeakGradientOn Q g (fun x i => fderiv ℝ g x (basisVec i)) := by
  intro i φ hφs hφc hφQ
  let v := basisVec i
  have hdφ : Continuous (fun x => fderiv ℝ φ x v) :=
    (hφs.continuous_fderiv (by simp)).clm_apply continuous_const
  have hφL : MemL2On Q φ :=
    (hφs.continuous.memLp_of_hasCompactSupport hφc).restrict _
  have hdφL : MemL2On Q (fun x => fderiv ℝ φ x v) :=
    (hdφ.memLp_of_hasCompactSupport (hφc.fderiv_apply (𝕜 := ℝ) v)).restrict _
  have hφsub := (subset_tsupport φ).trans hφQ
  have hdφsub := (subset_tsupport (fun x => fderiv ℝ φ x v)).trans
    ((tsupport_fderiv_apply_subset (𝕜 := ℝ) (f := φ) v).trans hφQ)
  have h1 := (integrableOn_iff_integrable_of_support_subset
    ((Function.support_mul_subset_right _ _).trans hφsub)).mp ((hD i).integrable_mul hφL)
  have h2 := (integrableOn_iff_integrable_of_support_subset
    ((Function.support_mul_subset_right _ _).trans hdφsub)).mp (hg.integrable_mul hdφL)
  have h3 := (integrableOn_iff_integrable_of_support_subset
    ((Function.support_mul_subset_right _ _).trans hφsub)).mp (hg.integrable_mul hφL)
  have he := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable h1 h2 h3
    (fun x hx => hd x (hφQ hx)) (fun x _ => hφs.differentiable (by simp) x)
  have hout₁ : ∀ x ∉ Q, g x * fderiv ℝ φ x v = 0 := by
    intro x hx
    rw [Function.notMem_support.mp (fun h => hx (hdφsub h)), mul_zero]
  have hout₂ : ∀ x ∉ Q, fderiv ℝ g x v * φ x = 0 := by
    intro x hx
    rw [Function.notMem_support.mp (fun h => hx (hφsub h)), mul_zero]
  change ∫ x in Q, g x * fderiv ℝ φ x v ∂volume =
    -∫ x in Q, fderiv ℝ g x v * φ x ∂volume
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero hout₁,
    setIntegral_eq_integral_of_forall_compl_eq_zero hout₂]
  exact he

open scoped Classical in
private theorem trace_continuousOn_piecewise_mollification {z : Vec d} {r : ℝ} (hr : 0 < r)
    {K α : ℝ≥0} (hα : 0 < α) {f : Vec d → ℝ}
    (hf : HolderOnWith K α f (closure (openCube z r))) :
    ContinuousOn ((openCube z r).piecewise (traceMollify (openCube z r)
      (traceCubeSmoothingScale z r) f) f) (closure (openCube z r)) := by
  classical
  let Q := openCube z r
  let s := traceCubeSmoothingScale z r
  let g := Q.piecewise (traceMollify Q s f) f
  have hQ := trace_openCube_domain z r
  have hs : ContDiff ℝ 1 s := (contDiff_traceCubeSmoothingScale z r).of_le (by simp)
  have h : ∀ x ∈ Q, DifferentiableAt ℝ (traceMollify Q s f) x := fun x hx =>
    (hasFDerivAt_traceMollify hQ hs (hf.continuousOn hα)
      (traceCubeSmoothingScale_pos hr hx)).differentiableAt
  intro x hx
  by_cases hxQ : x ∈ Q
  · have he : g =ᶠ[𝓝 x] traceMollify Q s f := by
      filter_upwards [hQ.isOpen.eventually_mem hxQ] with y hy
      exact piecewise_eq_of_mem Q _ _ hy
    exact ((h x hxQ).continuousAt.congr he.symm).continuousWithinAt
  · change Tendsto g (𝓝[closure Q] x) (𝓝 (g x))
    rw [show g x = f x from piecewise_eq_of_notMem Q _ _ hxQ]
    have hsx : s x = 0 := traceCubeSmoothingScale_zero_boundary hr hx hxQ
    have hst : Tendsto s (𝓝[closure Q] x) (𝓝 0) := hsx ▸ hs.continuous.continuousWithinAt
    have hαr : 0 < (α : ℝ) := hα
    have hlim := (hst.rpow_const_nhds_zero hαr).const_mul (K : ℝ)
    rw [mul_zero] at hlim
    have he : Tendsto (fun y => ‖g y - f y‖) (𝓝[closure Q] x) (𝓝 0) := by
      apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hlim
      filter_upwards [self_mem_nhdsWithin] with y hycl
      by_cases hy : y ∈ Q
      · rw [show g y = traceMollify Q s f y from piecewise_eq_of_mem Q _ _ hy]
        exact norm_traceMollify_sub_le hQ hf hα hy (traceCubeSmoothingScale_pos hr hy)
          (trace_closedBall_smoothingScale_subset hr hy)
      · rw [show g y = f y from piecewise_eq_of_notMem Q _ _ hy, sub_self, norm_zero]
        rw [show s y = 0 from traceCubeSmoothingScale_zero_boundary hr hycl hy,
          Real.zero_rpow hαr.ne', mul_zero]
    have hdiff : Tendsto (fun y => g y - f y) (𝓝[closure Q] x) (𝓝 0) :=
      tendsto_zero_iff_norm_tendsto_zero.mpr he
    simpa only [sub_add_cancel, zero_add] using hdiff.add (hf.continuousOn hα x hx)

/-- A Hölder representative of exponent `α > 1/2` has an energy-bounded
lift of its boundary values. The bound is uniform over cube centers and
data. Any `H¹` function represented by the data differs from the lift
by a zero-trace weak test. -/
theorem exists_trace_openCube_holder_lift (d : ℕ) {r : ℝ} (hr : 0 < r)
    {α : ℝ≥0} (hα : (1 / 2 : ℝ) < α) (hα₁ : α ≤ 1) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ (z : Vec d) (K : ℝ≥0) (f : Vec d → ℝ),
      HolderOnWith K α f (closure (openCube z r)) →
      ∃ v : H1Function (openCube z r),
        ContinuousOn v.toFun (closure (openCube z r)) ∧
        EqOn v.toFun f (closure (openCube z r) \ openCube z r) ∧
        eLpNorm v.grad 2 (volume.restrict (openCube z r)) ≤ C * K ∧
        ∀ u : H1Function (openCube z r),
          u.toFun =ᵐ[volume.restrict (openCube z r)] f →
          MemH10 (openCube z r) (fun x => u.toFun x - v.toFun x) := by
  classical
  let k := (α : ℝ) - 1
  have hαpos : 0 < α := by exact_mod_cast (show 0 < (α : ℝ) by linarith only [hα])
  have hk : -1 < k * 2 := by dsimp [k]; linarith only [hα]
  have hk0 : k ≤ 0 := sub_nonpos.mpr (by exact_mod_cast hα₁)
  obtain ⟨B, hB, hker⟩ := exists_traceSmoothingKernel_derivative_bound d
  obtain ⟨D, hD, hDs⟩ := exists_traceCubeSmoothingScale_fderiv_bound d hr
  let A := (2 : ℝ) ^ d * B * (1 + D)
  have hA : 0 ≤ A := by dsimp [A]; positivity
  let N := eLpNorm (fun x => traceCubeSmoothingScale (0 : Vec d) r x ^ k)
    2 (volume.restrict (openCube 0 r))
  have hN : N ≠ ⊤ := (memLp_rpow_traceCubeSmoothingScale (z := 0) hr hk hk0).eLpNorm_ne_top
  refine ⟨ENNReal.ofReal A * N, ENNReal.mul_ne_top ENNReal.ofReal_ne_top hN, ?_⟩
  intro z K f hf
  let Q := openCube z r
  let s := traceCubeSmoothingScale z r
  let g := Q.piecewise (traceMollify Q s f) f
  let G (x : Vec d) (i : Fin d) := fderiv ℝ g x (basisVec i)
  have hQ := trace_openCube_domain z r
  let : IsFiniteMeasure (volume.restrict Q) := hQ.isFiniteMeasure_restrict_volume
  have hs : ContDiff ℝ 1 s := (contDiff_traceCubeSmoothingScale z r).of_le (by simp)
  have hpos : ∀ x ∈ Q, 0 < s x := fun _ hx => traceCubeSmoothingScale_pos hr hx
  have hball : ∀ x ∈ Q, Metric.closedBall x (s x) ⊆ Q :=
    fun _ hx => trace_closedBall_smoothingScale_subset hr hx
  have hc : ContinuousOn g (closure Q) := trace_continuousOn_piecewise_mollification hr hαpos hf
  have hEq : ∀ x ∈ Q, g =ᶠ[𝓝 x] traceMollify Q s f := by
    intro x hx
    filter_upwards [hQ.isOpen.eventually_mem hx] with y hy
    exact piecewise_eq_of_mem Q _ _ hy
  have hd : ∀ x ∈ Q, DifferentiableAt ℝ g x := fun x hx =>
    ((hasFDerivAt_traceMollify hQ hs (hf.continuousOn hαpos)
      (hpos x hx)).differentiableAt.congr_of_eventuallyEq (hEq x hx))
  have hgrad : ∀ x ∈ Q, ‖fderiv ℝ g x‖ ≤ A * (K : ℝ) * s x ^ k := by
    intro x hx
    rw [(hEq x hx).fderiv_eq]
    refine norm_fderiv_traceMollify_le hQ hf hαpos hs hpos hball ?_ hx
    intro y hy t
    refine (hker s (hs.differentiable one_ne_zero y) (hpos y hy) t).trans ?_
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (add_le_add_right (hDs z y hy) 1) hB)
      (inv_nonneg.mpr (pow_nonneg (hpos y hy).le _))
  have hdG : ∀ x ∈ Q, ∀ i, ‖G x i‖ ≤ A * (K : ℝ) * s x ^ k := by
    intro x hx i
    have hi : ‖basisVec i‖ ≤ 1 := by
      apply (pi_norm_le_iff_of_nonneg zero_le_one).2
      intro j
      rw [basisVec_apply i j]
      split_ifs <;> simp
    exact ((fderiv ℝ g x).le_opNorm _).trans
      ((mul_le_mul_of_nonneg_left hi (norm_nonneg _)).trans (by simpa only [mul_one] using hgrad x hx))
  have hGmeas : Measurable G :=
    Measurable.of_eval fun i => measurable_fderiv_apply_const (𝕜 := ℝ) (f := g) (basisVec i)
  have hpower : MemLp (fun x => s x ^ k) 2 (volume.restrict Q) :=
    memLp_rpow_traceCubeSmoothingScale hr hk hk0
  have hDom : MemLp (fun x => A * (K : ℝ) * s x ^ k) 2 (volume.restrict Q) :=
    hpower.const_smul (A * (K : ℝ))
  have hGL : GradMemL2On Q G := by
    intro i
    refine hDom.of_le (measurable_fderiv_apply_const (𝕜 := ℝ) (f := g)
      (basisVec i)).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem hQ.isOpen.measurableSet] with x hx
    exact (hdG x hx i).trans (Real.le_norm_self _)
  have hg : MemL2On Q g := by
    obtain ⟨M, hM⟩ := hQ.isBoundedDomain.isBounded.isCompact_closure.exists_bound_of_continuousOn hc
    exact MemLp.of_bound ((hc.mono subset_closure).aestronglyMeasurable hQ.isOpen.measurableSet)
      M ((ae_restrict_mem hQ.isOpen.measurableSet).mono fun x hx => hM x (subset_closure hx))
  let v : H1Function Q := ⟨g, G, hg, hGL, trace_hasWeakGradient_of_differentiableOn hd hg hGL⟩
  refine ⟨v, hc, fun x hx => piecewise_eq_of_notMem Q _ _ hx.2, ?_, ?_⟩
  · have hgB : eLpNorm G 2 (volume.restrict Q) ≤
        eLpNorm (fun x => A * (K : ℝ) * s x ^ k) 2 (volume.restrict Q) := by
      refine eLpNorm_mono_ae_real hGmeas.aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem hQ.isOpen.measurableSet] with x hx
      exact (pi_norm_le_iff_of_nonneg (show 0 ≤ A * (K : ℝ) * s x ^ k from
        mul_nonneg (mul_nonneg hA K.coe_nonneg) (Real.rpow_nonneg (hpos x hx).le _))).2 (hdG x hx)
    refine hgB.trans_eq ?_
    change eLpNorm ((A * (K : ℝ)) • (fun x => s x ^ k)) 2 (volume.restrict Q) = _
    rw [eLpNorm_const_smul, traceCubeSmoothingScale_rpow_eLpNorm_translate z hr hk hk0,
      Real.enorm_eq_ofReal_abs, abs_of_nonneg (by positivity),
      ENNReal.ofReal_mul hA, ENNReal.ofReal_coe_nnreal]
    change ENNReal.ofReal A * (K : ℝ≥0∞) * N = (ENNReal.ofReal A * N) * K
    ac_rfl
  · intro u hu
    have hae : (u - v).toFun =ᵐ[volume.restrict Q] (fun x => f x - g x) := by
      filter_upwards [hu] with x hx
      rw [congrFun (H1Function.sub_toFun u v) x]
      change u.toFun x - g x = f x - g x
      rw [hx]
    rw [← H1Function.sub_toFun u v]
    refine memH10_trace_of_continuous_zero_boundary hr (u - v)
      ((hf.continuousOn hαpos).sub hc) ?_ hae
    intro x _ hx
    change f x - g x = 0
    rw [show g x = f x from piecewise_eq_of_notMem Q _ _ hx, sub_self]

end SpontaneousStochasticity.Trace
