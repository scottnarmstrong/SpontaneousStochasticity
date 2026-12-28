module

public import SpontaneousStochasticity.Deductions.Commutator.Difference

/-! # Integration by parts with a regularized coefficient -/

public section

namespace SpontaneousStochasticity.Deductions.Commutator

open MeasureTheory FourierTransform Endpoint
open scoped ENNReal

noncomputable section

variable {d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)
local notation "L²" => Lp (α := E) ℂ 2 volume

open scoped SchwartzMap Convolution ContDiff
open MeasureTheory.Measure Function LineDeriv TemperedDistribution

local notation "mulℝ" => ContinuousLinearMap.lsmul ℝ ℝ
local notation "ι₂" => Lp.toTemperedDistributionCLM ℂ (volume : Measure E) 2

theorem reflected_deriv {a : E → ℝ} (ha : ContDiff ℝ ∞ a) (x y m : E) :
    fderiv ℝ (a ∘ (x - ·)) y m = -derivKernel a m (x-y) := by
  have hs : HasFDerivAt (fun z : E => x - z) (-ContinuousLinearMap.id ℝ E) y := by
    change HasFDerivAt ((fun _ : E => x) - id) _ y
    simpa only [zero_sub] using (hasFDerivAt_const x y).sub (hasFDerivAt_id y)
  rw [(((ha.differentiable (by simp)) (x-y)).hasFDerivAt.comp y hs).fderiv]
  simp [derivKernel]

theorem test_parts {k : E → ℝ} (hk : ContDiff ℝ ∞ k) (hc : HasCompactSupport k)
    {u v : L²} {m : E} (hv : lineDerivOp m (ι₂ u) = ι₂ v) :
    (∫ y, k y • v y) = ∫ y, (-derivKernel k m y) • u y := by
  let ψ := (hc.comp_left Complex.ofReal_zero).toSchwartzMap (Complex.ofRealCLM.contDiff.comp hk)
  have he := congrArg (fun D : 𝓢'(E, ℂ) => D ψ) hv.symm
  rw [Lp.toTemperedDistributionCLM_apply, Lp.toTemperedDistribution_apply,
    TemperedDistribution.lineDerivOp_apply_apply, Lp.toTemperedDistributionCLM_apply,
    Lp.toTemperedDistribution_apply] at he
  simp only [smul_eq_mul] at he
  change (∫ y, Complex.ofReal (k y) * v y) = _ at he
  simp only [Complex.real_smul, Complex.ofReal_neg]
  refine he.trans (integral_congr_ae ?_)
  filter_upwards with y
  have hd := Complex.ofRealCLM.hasFDerivAt.comp y (hk.differentiable (by simp) y).hasFDerivAt
  rw [_root_.neg_apply, SchwartzMap.lineDerivOp_apply_eq_fderiv]
  change -(fderiv ℝ (Complex.ofRealCLM ∘ k) y m) * u y = _
  rw [hd.fderiv]
  rfl

/-- In the high regime the derivative falls on the kernel difference
or on the smoothed coefficient. -/
theorem comm_parts {a c : E → ℝ} (ha : ContDiff ℝ ∞ a) (hc : HasCompactSupport a)
    (hs : ContDiff ℝ ∞ c) {u v : L²} {m : E} (hv : lineDerivOp m (ι₂ u) = ι₂ v) (x : E) :
    comm a c v x = comm (derivKernel a m) c u x -
      (a ⋆[mulℝ, volume] fun y => derivKernel c m y • u y) x := by
  let k := fun y => a (x-y) * (c y - c x)
  have hk : ContDiff ℝ ∞ k := (ha.comp (show ContDiff ℝ ∞ (fun z : E => x-z) by fun_prop)).mul
    (hs.sub contDiff_const)
  have hks : HasCompactSupport k :=
    (hc.comp_homeomorph (Homeomorph.subLeft x)).mul_right
  have hi {p : E → ℝ} (hp : Continuous p) (hpc : HasCompactSupport p)
      {q : E → ℝ} (hq : Continuous q) :
      Integrable (fun y => (p (x-y) * q y) • u y) volume :=
    ((Lp.memLp u).locallyIntegrable (by norm_num)).integrable_smul_left_of_hasCompactSupport
      ((hp.comp (show Continuous (fun z : E => x-z) by fun_prop)).mul hq)
      ((hpc.comp_homeomorph (Homeomorph.subLeft x)).mul_right (f' := q))
  change (∫ y, k y • v y) = _
  rw [test_parts hk hks hv, comm, convolution_lsmul_swap]
  simp_rw [← mul_smul]
  have he := hi (q := fun y => c y - c x) (deriv_smooth ha m).continuous (hc.fderiv_apply ℝ m)
    (hs.continuous.sub continuous_const)
  rw [← integral_sub he (hi ha.continuous hc (deriv_smooth hs m).continuous)]
  apply integral_congr_ae
  filter_upwards with y
  unfold derivKernel k
  change -fderiv ℝ ((a ∘ (x - ·)) * fun z => c z - c x) y m • u y = _
  rw [fderiv_mul ((ha.comp (show ContDiff ℝ ∞ (fun z : E => x-z) by fun_prop)).differentiable
    (by simp) y) ((hs.sub (contDiff_const (c := c x))).differentiable (by simp) y),
    fderiv_sub_const, _root_.add_apply, _root_.smul_apply,
    _root_.smul_apply, reflected_deriv ha]
  rw [← sub_smul]
  congr 1
  simp only [derivKernel, smul_eq_mul, comp_apply]
  ring

end

end SpontaneousStochasticity.Deductions.Commutator
