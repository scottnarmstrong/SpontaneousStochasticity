module

public import SpontaneousStochasticity.Endpoint.DistributionMollifier
public import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.Distribution.SchwartzSpace.Deriv

/-! # The spatial derivative of a mollified L² distribution -/

public section

namespace SpontaneousStochasticity.Endpoint

open Function MeasureTheory TemperedDistribution LineDeriv
open scoped SchwartzMap Convolution ContDiff

variable {d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

private theorem fderiv_dyadicMollifierTest (n : ℕ) (x y m : E) :
    fderiv ℝ (dyadicMollifierTest n x : E → ℂ) y m =
      -Complex.ofReal (fderiv ℝ (dyadicMollifier n : E → ℝ) (x - y) m) := by
  let L : E →L[ℝ] ℝ := fderiv ℝ (dyadicMollifier n : E → ℝ) (x - y)
  have hk : HasFDerivAt (dyadicMollifier n : E → ℝ) L (x - y) :=
    ((dyadicMollifier_contDiff n).differentiable (by simp)).differentiableAt.hasFDerivAt
  have ha : HasFDerivAt (fun z : E => x - z) (-ContinuousLinearMap.id ℝ E) y := by
    change HasFDerivAt ((fun _ : E => x) - id) _ y
    simpa only [zero_sub] using (hasFDerivAt_const x y).sub (hasFDerivAt_id y)
  have h := Complex.ofRealCLM.hasFDerivAt.comp y (hk.comp y ha)
  have ht : (dyadicMollifierTest n x : E → ℂ) =
      fun z => Complex.ofReal (dyadicMollifier n (x - z)) :=
    funext (dyadicMollifierTest_apply n x)
  rw [ht]
  change fderiv ℝ (Complex.ofRealCLM ∘ dyadicMollifier n ∘ (x - ·)) y m = _
  rw [h.fderiv]
  simp [L]

/-- Directional differentiation of a mollified function uses the directional
derivative of the kernel. -/
theorem fderiv_dyadicSmooth_apply_of_locallyIntegrable (n : ℕ) {f : E → ℂ}
    (hf : LocallyIntegrable f volume) (x m : E) :
    fderiv ℝ (dyadicSmooth n f) x m =
      ∫ y : E, (fderiv ℝ (dyadicMollifier n : E → ℝ) (x - y) m) • f y ∂volume := by
  let L : ℂ →L[ℝ] ℝ →L[ℝ] ℂ := (ContinuousLinearMap.lsmul ℝ ℝ).flip
  have hk : ContDiff ℝ 1 (dyadicMollifier n : E → ℝ) :=
    (dyadicMollifier_contDiff n).of_le (by simp)
  have hd := (hasCompactSupport_dyadicMollifier n).hasFDerivAt_convolution_right L hf hk x
  have hconv : dyadicSmooth n f = f ⋆[L, volume] dyadicMollifier n := by
    rw [dyadicSmooth, ← convolution_flip]
  rw [hconv, hd.fderiv, convolution_def]
  have hi : Integrable (fun y : E => L.precompR E (f y)
      (fderiv ℝ (dyadicMollifier n : E → ℝ) (x - y))) volume :=
    ((hasCompactSupport_dyadicMollifier n).fderiv ℝ).convolutionExists_right
      (L.precompR E) hf (hk.continuous_fderiv one_ne_zero) x
  rw [ContinuousLinearMap.integral_apply hi]
  rfl

/-- Smoothing a distributional derivative of an L² density gives the
classical derivative of the smoothed function, with the sign from the
distributional integration by parts. -/
theorem dyadicSmoothDistribution_lineDerivOp_toTemperedDistribution (n : ℕ)
    (u : Lp (α := E) ℂ 2 volume) (x m : E) :
    dyadicSmoothDistribution n (lineDerivOp m (Lp.toTemperedDistribution u)) x =
      fderiv ℝ (dyadicSmooth n (u : E → ℂ)) x m := by
  rw [dyadicSmoothDistribution, TemperedDistribution.lineDerivOp_apply_apply,
    Lp.toTemperedDistribution_apply,
    fderiv_dyadicSmooth_apply_of_locallyIntegrable n ((Lp.memLp u).locallyIntegrable (by norm_num))]
  apply integral_congr_ae
  filter_upwards with y
  rw [neg_apply, SchwartzMap.lineDerivOp_apply_eq_fderiv,
    fderiv_dyadicMollifierTest, neg_neg, smul_eq_mul, Complex.real_smul]

end SpontaneousStochasticity.Endpoint
