module

public import SpontaneousStochasticity.Endpoint.Mollifier
public import Mathlib.Analysis.Distribution.TemperedDistribution
import Mathlib.Analysis.Calculus.ContDiff.Convolution

/-! # Mollification of tempered distributions by translated compact tests -/

public section

namespace SpontaneousStochasticity.Endpoint

open Function MeasureTheory Set TemperedDistribution
open scoped SchwartzMap Convolution ContDiff

variable {d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

theorem hasCompactSupport_dyadicMollifier (n : ℕ) :
    HasCompactSupport (dyadicMollifier n : E → ℝ) := by
  apply (isCompact_closedBall (0 : E) ((2 : ℝ)⁻¹ ^ n)).of_isClosed_subset isClosed_closure
  apply closure_minimal _ Metric.isClosed_closedBall
  intro x hx
  by_contra! h
  exact hx (dyadicMollifier_eq_zero n (le_of_lt (by
    simpa only [Metric.mem_closedBall, dist_zero_right, not_le] using h)))

private theorem shiftedKernel_hasCompactSupport (n : ℕ) (x : E) :
    HasCompactSupport (fun y : E => Complex.ofReal (dyadicMollifier n (x - y))) := by
  apply (isCompact_closedBall x ((2 : ℝ)⁻¹ ^ n)).of_isClosed_subset isClosed_closure
  apply closure_minimal _ Metric.isClosed_closedBall
  intro y hy
  by_contra! h
  have hy' : (2 : ℝ)⁻¹ ^ n ≤ ‖x - y‖ := le_of_lt (by
    simpa only [Metric.mem_closedBall, dist_eq_norm, norm_sub_rev y x, not_le] using h)
  exact hy (by dsimp only; rw [dyadicMollifier_eq_zero n hy', Complex.ofReal_zero])

/-- The compact Schwartz test whose value at `y` is the kernel at `x-y`. -/
noncomputable def dyadicMollifierTest (n : ℕ) (x : E) : 𝓢(E, ℂ) :=
  (shiftedKernel_hasCompactSupport n x).toSchwartzMap
    (Complex.ofRealCLM.contDiff.comp ((dyadicMollifier_contDiff n).comp (by fun_prop)))

theorem dyadicMollifierTest_apply (n : ℕ) (x y : E) :
    dyadicMollifierTest n x y = Complex.ofReal (dyadicMollifier n (x - y)) := by
  rw [dyadicMollifierTest]
  rfl

theorem support_dyadicMollifierTest_subset_ball (n : ℕ) (x : E) :
    support (dyadicMollifierTest n x) ⊆ Metric.ball x ((2 : ℝ)⁻¹ ^ n) := by
  intro y hy
  rw [Metric.mem_ball, dist_eq_norm, norm_sub_rev]
  by_contra! h
  exact hy (by rw [dyadicMollifierTest_apply, dyadicMollifier_eq_zero n h, Complex.ofReal_zero])

/-- Mollification defined by applying the tempered distribution to the shifted kernel. -/
@[expose] noncomputable def dyadicSmoothDistribution (n : ℕ) (D : 𝓢'(E, ℂ)) (x : E) : ℂ :=
  D (dyadicMollifierTest n x)

/-- A local distributional equality suffices for equality of the mollifications
at any point whose smoothing ball lies in the locality region. -/
theorem dyadicSmoothDistribution_congr (n : ℕ) {D D' : 𝓢'(E, ℂ)} {x : E} {U : Set E}
    (hx : Metric.ball x ((2 : ℝ)⁻¹ ^ n) ⊆ U)
    (h : ∀ φ : 𝓢(E, ℂ), support φ ⊆ U → D φ = D' φ) :
    dyadicSmoothDistribution n D x = dyadicSmoothDistribution n D' x :=
  h _ ((support_dyadicMollifierTest_subset_ball n x).trans hx)

/-- Distributional smoothing agrees with ordinary convolution on L² densities. -/
theorem dyadicSmoothDistribution_toTemperedDistribution (n : ℕ) (u : Lp (α := E) ℂ 2 volume)
    (x : E) :
    dyadicSmoothDistribution n (Lp.toTemperedDistribution u) x = dyadicSmooth n u x := by
  rw [dyadicSmoothDistribution, Lp.toTemperedDistribution_apply, dyadicSmooth, convolution_lsmul_swap]
  apply integral_congr_ae
  filter_upwards with y
  rw [dyadicMollifierTest_apply, smul_eq_mul, Complex.real_smul]

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem contDiff_dyadicSmooth_of_locallyIntegrable (n : ℕ) {f : E → F}
    (hf : LocallyIntegrable f volume) :
    ContDiff ℝ ∞ (dyadicSmooth n f) :=
  (hasCompactSupport_dyadicMollifier n).contDiff_convolution_left
    (ContinuousLinearMap.lsmul ℝ ℝ) (dyadicMollifier_contDiff n) hf

end SpontaneousStochasticity.Endpoint
