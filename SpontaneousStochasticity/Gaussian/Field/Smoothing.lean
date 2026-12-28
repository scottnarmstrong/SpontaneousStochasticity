module

public import SpontaneousStochasticity.Gaussian.Field.SheetLimit
public import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.MeasureTheory.Function.LpSpace.Indicator
import Mathlib.Topology.UniformSpace.LocallyUniformConvergence

/-! # Smoothing a local sheet path

Convolution with a smooth compactly supported profile differentiates in the profile.
On a compact set of spatial arguments, all the convolutions use one closed box of
the sheet. The (L^2) error on that box controls the uniform error.
-/

public section

namespace SpontaneousStochasticity.Gaussian

open Filter Homogenization MeasureTheory Set
open scoped ENNReal Pointwise Topology

variable {d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Convolution against a scalar sheet path with the profile evaluated at `x - w`. -/
@[expose] noncomputable def gaussianSheetSmooth (p : Vec d → E) (F : Vec d → ℝ)
    (x : Vec d) : E :=
  ∫ w, F w • p (x - w)

private theorem gaussianSheetSmooth_eq_convolution (p : Vec d → E) (F : Vec d → ℝ) :
    gaussianSheetSmooth p F =
      MeasureTheory.convolution F p (ContinuousLinearMap.lsmul ℝ ℝ) volume :=
  rfl

theorem integrable_gaussianSheetSmooth {p : Vec d → E} {F : Vec d → ℝ}
    (hcp : HasCompactSupport p) (hp : Continuous p) (hF : LocallyIntegrable F volume) (x : Vec d) :
    Integrable (fun w => F w • p (x - w)) volume :=
  (hcp.convolutionExists_right (ContinuousLinearMap.lsmul ℝ ℝ) hF hp x).integrable

theorem contDiff_gaussianSheetSmooth [CompleteSpace E] {p : Vec d → E} {F : Vec d → ℝ}
    {n : ℕ∞} (hcp : HasCompactSupport p) (hp : ContDiff ℝ n p)
    (hF : LocallyIntegrable F volume) : ContDiff ℝ n (gaussianSheetSmooth p F) := by
  rw [gaussianSheetSmooth_eq_convolution]
  exact hcp.contDiff_convolution_right (ContinuousLinearMap.lsmul ℝ ℝ) hF hp

theorem hasFDerivAt_gaussianSheetSmooth [CompleteSpace E] {p : Vec d → E} {F : Vec d → ℝ}
    (hcp : HasCompactSupport p) (hp : ContDiff ℝ 1 p) (hF : LocallyIntegrable F volume)
    (x : Vec d) :
    HasFDerivAt (gaussianSheetSmooth p F) (gaussianSheetSmooth (fderiv ℝ p) F x) x := by
  rw [gaussianSheetSmooth_eq_convolution]
  exact hcp.hasFDerivAt_convolution_right (ContinuousLinearMap.lsmul ℝ ℝ) hF hp x

omit [NormedSpace ℝ E] in
private theorem eq_zero_of_notMem_gaussianSmoothingBox {p : Vec d → E} {K : Set (Vec d)}
    {R : ℕ} {x w : Vec d} (hR : -tsupport p + K ⊆ gaussianSheetBox d R)
    (hx : x ∈ K) (hw : w ∉ gaussianSheetBox d R) : p (x - w) = 0 := by
  by_contra hp
  apply hw
  apply hR
  exact ⟨-(x - w), Set.neg_mem_neg.2 (subset_tsupport p hp), x, hx, by simp⟩

/-- A compact set of convolution arguments uses only a single sheet box. -/
theorem gaussianSheetSmooth_eq_box {p : Vec d → E} {K : Set (Vec d)} {R : ℕ} {x : Vec d}
    (hR : -tsupport p + K ⊆ gaussianSheetBox d R) (hx : x ∈ K) (F : Vec d → ℝ) :
    gaussianSheetSmooth p F x = ∫ w in gaussianSheetBox d R, F w • p (x - w) := by
  rw [gaussianSheetSmooth, ← setIntegral_univ]
  refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero MeasurableSet.univ (subset_univ _) ?_
  intro w hw
  rw [eq_zero_of_notMem_gaussianSmoothingBox hR hx hw.2, smul_zero]

private theorem gaussianSheetSmooth_eq_indicator_box {p : Vec d → E} {K : Set (Vec d)}
    {R : ℕ} {x : Vec d} (hR : -tsupport p + K ⊆ gaussianSheetBox d R) (hx : x ∈ K)
    (F : Vec d → ℝ) :
    gaussianSheetSmooth p F x = gaussianSheetSmooth p ((gaussianSheetBox d R).indicator F) x := by
  rw [gaussianSheetSmooth_eq_box hR hx F, gaussianSheetSmooth_eq_box hR hx]
  apply setIntegral_congr_fun (measurableSet_gaussianSheetBox d R)
  intro w hw
  simp only [indicator_of_mem hw]

private theorem norm_gaussianSheetSmooth_of_mem_box {p : Vec d → E} {K : Set (Vec d)}
    {R : ℕ} {x : Vec d} (hcp : HasCompactSupport p) (hp : Continuous p)
    (hR : -tsupport p + K ⊆ gaussianSheetBox d R) (hx : x ∈ K) (F : GaussianSheetL2 d R) :
    ‖gaussianSheetSmooth p F x‖ ≤
      ‖ContinuousLinearMap.lsmul ℝ ℝ (E := E)‖ * (eLpNorm p 2 volume).toReal * ‖F‖ := by
  rw [gaussianSheetSmooth_eq_indicator_box hR hx F, gaussianSheetSmooth_eq_convolution]
  have hpLp : MemLp p 2 volume := hp.memLp_of_hasCompactSupport hcp
  have hF : MemLp ((gaussianSheetBox d R).indicator F) 2 (volume : Measure (Vec d)) :=
    (memLp_indicator_iff_restrict (measurableSet_gaussianSheetBox d R)).2 (Lp.memLp F)
  have he := enorm_convolution_le (p := 2) (q := 2) (ContinuousLinearMap.lsmul ℝ ℝ)
    hF.aestronglyMeasurable hpLp.aestronglyMeasurable x
  have h := ENNReal.toReal_mono (by finiteness) he
  rw [toReal_enorm, ENNReal.toReal_mul, ENNReal.toReal_mul, toReal_enorm,
    eLpNorm_indicator_eq_eLpNorm_restrict (measurableSet_gaussianSheetBox d R),
    ← Lp.norm_def] at h
  simpa only [mul_right_comm] using h

/-- Local convergence in box (L^2) implies locally uniform convergence after convolution. -/
theorem tendstoLocallyUniformly_gaussianSheetSmooth {p : Vec d → E}
    {F : ℕ → Vec d → ℝ} {G : Vec d → ℝ}
    (hcp : HasCompactSupport p) (hp : Continuous p)
    (hF : ∀ n, LocallyIntegrable (F n) volume) (hG : LocallyIntegrable G volume)
    (hbox : ∀ R, ∃ (f : ℕ → GaussianSheetL2 d R) (g : GaussianSheetL2 d R),
      (∀ n, f n =ᵐ[(volume : Measure (Vec d)).restrict (gaussianSheetBox d R)] F n) ∧
        g =ᵐ[(volume : Measure (Vec d)).restrict (gaussianSheetBox d R)] G ∧
        Tendsto f atTop (𝓝 g)) :
    TendstoLocallyUniformly (fun n => gaussianSheetSmooth p (F n))
      (gaussianSheetSmooth p G) atTop := by
  refine tendstoLocallyUniformly_iff_forall_isCompact.2 fun K hK => ?_
  obtain ⟨R, hR⟩ := exists_subset_gaussianSheetBox (hcp.isCompact.neg.add hK)
  obtain ⟨f, g, hf, hg, hlim⟩ := hbox R
  let C := ‖ContinuousLinearMap.lsmul ℝ ℝ (E := E)‖ * (eLpNorm p 2 volume).toReal
  have hzero : Tendsto (fun n => C * ‖g - f n‖) atTop (𝓝 0) := by
    simpa only [sub_self, norm_zero, mul_zero] using ((tendsto_const_nhds (x := g)).sub hlim).norm.const_mul C
  refine Metric.tendstoUniformlyOn_iff.2 fun ε hε => ?_
  filter_upwards [hzero.eventually (gt_mem_nhds hε)] with n hn x hx
  have he : gaussianSheetSmooth p G x - gaussianSheetSmooth p (F n) x =
      gaussianSheetSmooth p (g - f n : GaussianSheetL2 d R) x := by
    rw [gaussianSheetSmooth, gaussianSheetSmooth,
      ← integral_sub (integrable_gaussianSheetSmooth hcp hp hG x)
        (integrable_gaussianSheetSmooth hcp hp (hF n) x)]
    simp_rw [← sub_smul]
    change gaussianSheetSmooth p (fun w => G w - F n w) x = _
    rw [gaussianSheetSmooth_eq_box hR hx, gaussianSheetSmooth_eq_box hR hx]
    apply integral_congr_ae
    filter_upwards [hg, hf n, Lp.coeFn_sub g (f n)] with w hw hw' hw''
    rw [hw'', Pi.sub_apply, hw, hw']
  rw [dist_eq_norm, he]
  exact (norm_gaussianSheetSmooth_of_mem_box hcp hp hR hx _).trans_lt hn

end SpontaneousStochasticity.Gaussian
