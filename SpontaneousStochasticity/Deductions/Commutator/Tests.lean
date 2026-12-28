module

public import SpontaneousStochasticity.Deductions.Commutator.Smooth

/-! # Translated reflected tests for real smoothing kernels -/

public section

namespace SpontaneousStochasticity.Deductions.Commutator

open MeasureTheory FourierTransform Endpoint
open scoped ENNReal

noncomputable section

variable {d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)
local notation "L²" => Lp (α := E) ℂ 2 volume

open scoped SchwartzMap Convolution ContDiff
open Function LineDeriv TemperedDistribution

local notation "mulℝ" => ContinuousLinearMap.lsmul ℝ ℝ
local notation "ι₂" => Lp.toTemperedDistributionCLM ℂ (volume : Measure E) 2

/-- The reflection in the test is needed for nonsymmetric kernels. -/
def test {a : E → ℝ} (ha : ContDiff ℝ ∞ a) (hc : HasCompactSupport a)
    (x : E) : 𝓢(E, ℂ) :=
  ((hc.comp_homeomorph (Homeomorph.subLeft x)).comp_left Complex.ofReal_zero).toSchwartzMap
    (Complex.ofRealCLM.contDiff.comp (ha.comp (by change ContDiff ℝ ∞ (fun z : E => x - z); fun_prop)))

@[simp] theorem test_apply {a : E → ℝ} (ha : ContDiff ℝ ∞ a) (hc : HasCompactSupport a)
    (x y : E) : test ha hc x y = Complex.ofReal (a (x-y)) := by rfl

theorem test_density {a : E → ℝ} (ha : ContDiff ℝ ∞ a) (hc : HasCompactSupport a)
    (x : E) (u : L²) :
    ι₂ u (test ha hc x) = (a ⋆[mulℝ, volume] (u : E → ℂ)) x := by
  rw [Lp.toTemperedDistributionCLM_apply, Lp.toTemperedDistribution_apply,
    ← convolution_flip, convolution_def]
  apply integral_congr_ae
  filter_upwards with y
  rw [test_apply, smul_eq_mul, ← Complex.real_smul]
  rfl

theorem test_deriv {a : E → ℝ} (ha : ContDiff ℝ ∞ a) (hc : HasCompactSupport a) (x y m : E) :
    fderiv ℝ (test ha hc x : E → ℂ) y m = -Complex.ofReal (fderiv ℝ a (x-y) m) := by
  have hk := (ha.differentiable (by simp) (x-y)).hasFDerivAt
  have hs : HasFDerivAt (fun z : E => x - z) (-ContinuousLinearMap.id ℝ E) y := by
    change HasFDerivAt ((fun _ : E => x) - id) _ y
    simpa only [zero_sub] using (hasFDerivAt_const x y).sub (hasFDerivAt_id y)
  have h := Complex.ofRealCLM.hasFDerivAt.comp y (hk.comp y hs)
  change fderiv ℝ (Complex.ofRealCLM ∘ a ∘ (x - ·)) y m = _
  rw [h.fderiv]
  simp

/-- Distributional evaluation recovers the classical smoothed derivative. -/
theorem test_gradient {a : E → ℝ} (ha : ContDiff ℝ ∞ a) (hc : HasCompactSupport a)
    (x m : E) (u : L²) :
    lineDerivOp m (ι₂ u) (test ha hc x) =
      fderiv ℝ (fun w => ∫ y, a (w-y) • u y) x m := by
  have he : (fun w => ∫ y, a (w-y) • u y) = a ⋆[mulℝ, volume] (u : E → ℂ) := by
    rw [← convolution_flip]
    rfl
  rw [he, convolution_deriv ha hc ((Lp.memLp u).locallyIntegrable (by norm_num)),
    ← convolution_flip, convolution_def, TemperedDistribution.lineDerivOp_apply_apply,
    Lp.toTemperedDistributionCLM_apply, Lp.toTemperedDistribution_apply]
  apply integral_congr_ae
  filter_upwards with y
  rw [neg_apply, SchwartzMap.lineDerivOp_apply_eq_fderiv, test_deriv, neg_neg,
    smul_eq_mul, ← Complex.real_smul]
  rfl

end

end SpontaneousStochasticity.Deductions.Commutator
