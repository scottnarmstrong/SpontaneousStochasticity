module

public import SpontaneousStochasticity.PathResults.Interfaces.Laws
import all SpontaneousStochasticity.PathResults.Duality.Main
import SpontaneousStochasticity.Markov.PathRestart
import SpontaneousStochasticity.Interfaces.Markov
import MarkovProcess.Continuity.DenseTimeContinuousExtension
import MarkovProcess.Path.Stopping
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Measure.HasOuterApproxClosedProd
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.MeasureTheory.Integral.BoundedContinuousFunction

/-! # Lebesgue invariance by exhaustion of compact tests -/

public section

namespace SpontaneousStochasticity.Deductions.Invariant

open Filter Homogenization MarkovProcess MeasureTheory Set
open scoped BoundedContinuousFunction ENNReal NNReal Topology

variable {d : ℕ}

private noncomputable def cutoff (i : ℕ) : Vec d →ᵇ ℝ :=
  BoundedContinuousFunction.ofNormedAddCommGroup
    (fun x => min 1 (max 0 ((i : ℝ) + 1 - ‖x‖)))
    (continuous_const.min (continuous_const.max (continuous_const.sub continuous_norm)))
    1 (fun x => by
      rw [Real.norm_eq_abs, abs_of_nonneg (le_min zero_le_one (le_max_left _ _))]
      exact min_le_left _ _)

private theorem cutoff_nonneg (i : ℕ) (x : Vec d) : 0 ≤ cutoff i x :=
  le_min zero_le_one (le_max_left _ _)

private theorem cutoff_le_one (i : ℕ) (x : Vec d) : cutoff i x ≤ 1 :=
  min_le_left _ _

private theorem cutoff_compact (i : ℕ) : HasCompactSupport (cutoff (d := d) i) := by
  apply HasCompactSupport.of_support_subset_isCompact
    (isCompact_closedBall (0 : Vec d) ((i : ℝ) + 1))
  intro x hx
  by_contra hn
  have hnorm : (i : ℝ) + 1 < ‖x‖ := by
    simpa [Metric.mem_closedBall, dist_zero_right, not_le] using hn
  apply hx
  change min 1 (max 0 ((i : ℝ) + 1 - ‖x‖)) = 0
  rw [max_eq_left (by linarith), min_eq_right zero_le_one]

private theorem cutoff_mono (x : Vec d) : Monotone (fun i => cutoff i x) := by
  intro i j hij
  change min 1 (max 0 ((i : ℝ) + 1 - ‖x‖)) ≤ min 1 (max 0 ((j : ℝ) + 1 - ‖x‖))
  gcongr

private theorem cutoff_tendsto (x : Vec d) : Tendsto (fun i => cutoff i x) atTop (𝓝 1) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop ‖x‖] with i hi
  change 1 = min 1 (max 0 ((i : ℝ) + 1 - ‖x‖))
  exact (min_eq_left (by linarith [le_max_right (0 : ℝ) ((i : ℝ) + 1 - ‖x‖)])).symm

private theorem path_test_integrable (L : PathResults.Family d) (t : ℝ≥0)
    (f : Vec d →ᵇ ℝ) (x : Vec d) :
    Integrable (fun w : ContinuousPath (Vec d) => f (w t)) (L x).toMeasure := by
  exact Integrable.of_bound
    ((f.continuous.comp (ContinuousPath.continuous_eval t)).aestronglyMeasurable)
    ‖f‖ (ae_of_all _ fun w => f.norm_coe_le_norm (w t))

private theorem orbit_measurable (L : PathResults.Family d) (hL : Measurable L) (t : ℝ≥0)
    (f : Vec d →ᵇ ℝ) :
    Measurable (fun x => ∫ w, f (w t) ∂(L x).toMeasure) := by
  have hm : Measurable (fun w : ContinuousPath (Vec d) => f (w t)) :=
    (f.continuous.comp (ContinuousPath.continuous_eval t)).measurable
  simpa only [Markov.selectedPathKernel_apply] using
    (hm.stronglyMeasurable.integral_kernel (κ := Markov.selectedPathKernel L hL)).measurable

private theorem orbit_norm_le (L : PathResults.Family d) (t : ℝ≥0)
    (f : Vec d →ᵇ ℝ) (x : Vec d) :
    ‖∫ w, f (w t) ∂(L x).toMeasure‖ ≤ ‖f‖ := by
  simpa using norm_integral_le_of_norm_le_const
    (μ := (L x).toMeasure) (ae_of_all _ fun w => f.norm_coe_le_norm (w t))

private theorem orbit_cutoff_mono (R : PathResults.Family d) (t : ℝ≥0) (x : Vec d) :
    Monotone (fun i => ∫ w, cutoff i (w t) ∂(R x).toMeasure) := by
  intro i j hij
  exact integral_mono (path_test_integrable R t (cutoff i) x)
    (path_test_integrable R t (cutoff j) x) (fun w => cutoff_mono (w t) hij)

private theorem orbit_cutoff_tendsto (R : PathResults.Family d) (t : ℝ≥0) (x : Vec d) :
    Tendsto (fun i => ∫ w, cutoff i (w t) ∂(R x).toMeasure) atTop (𝓝 1) := by
  rw [← show (∫ _ : ContinuousPath (Vec d), (1 : ℝ) ∂(R x).toMeasure) = 1 by simp]
  exact integral_tendsto_of_tendsto_of_monotone
    (fun i => path_test_integrable R t (cutoff i) x) (integrable_const _)
    (ae_of_all _ fun w => cutoff_mono (w t)) (ae_of_all _ fun w => cutoff_tendsto (w t))

private theorem orbit_cutoff_nonneg (R : PathResults.Family d) (t : ℝ≥0) (i : ℕ) (x : Vec d) :
    0 ≤ ∫ w, cutoff i (w t) ∂(R x).toMeasure :=
  integral_nonneg (fun w => cutoff_nonneg i (w t))

private theorem orbit_cutoff_le_one (R : PathResults.Family d) (t : ℝ≥0) (i : ℕ) (x : Vec d) :
    (∫ w, cutoff i (w t) ∂(R x).toMeasure) ≤ 1 := by
  calc
    _ ≤ ∫ _ : ContinuousPath (Vec d), (1 : ℝ) ∂(R x).toMeasure :=
      integral_mono (path_test_integrable R t (cutoff i) x) (integrable_const _)
        (fun w => cutoff_le_one i (w t))
    _ = 1 := by simp

/-- Monotone exhaustion in the compact duality identity proves preservation
of the integral of each nonnegative compactly supported continuous test. -/
private theorem invariant_nonneg {L R : PathResults.Family d} (hL : Measurable L)
    (hR : Measurable R) (t : ℝ≥0) (f : Vec d →ᵇ ℝ) (hf : HasCompactSupport f)
    (hn : ∀ x, 0 ≤ f x)
    (hpair : ∀ g : Vec d →ᵇ ℝ, HasCompactSupport g →
      (∫ x, g x * (∫ w, f (w t) ∂(L x).toMeasure)) =
        ∫ x, f x * (∫ w, g (w t) ∂(R x).toMeasure)) :
    Integrable (fun x => ∫ w, f (w t) ∂(L x).toMeasure) ∧
      (∫ x, (∫ w, f (w t) ∂(L x).toMeasure)) = ∫ x, f x := by
  let P (x : Vec d) := ∫ w, f (w t) ∂(L x).toMeasure
  let T (i : ℕ) (x : Vec d) := ∫ w, cutoff i (w t) ∂(R x).toMeasure
  let A (i : ℕ) (x : Vec d) := cutoff i x * P x
  let B (i : ℕ) (x : Vec d) := f x * T i x
  have hmP : Measurable P := orbit_measurable L hL t f
  have hnP (x : Vec d) : 0 ≤ P x := integral_nonneg (fun w => hn (w t))
  have hiA (i : ℕ) : Integrable (A i) :=
    ((cutoff i).continuous.integrable_of_hasCompactSupport (cutoff_compact i)).mul_bdd
      hmP.aestronglyMeasurable (ae_of_all _ (orbit_norm_le L t f))
  have hiB (i : ℕ) : Integrable (B i) :=
    (f.continuous.integrable_of_hasCompactSupport hf).mul_bdd
      (orbit_measurable R hR t (cutoff i)).aestronglyMeasurable
      (ae_of_all _ fun x => by
        rw [Real.norm_eq_abs, abs_of_nonneg (orbit_cutoff_nonneg R t i x)]
        exact orbit_cutoff_le_one R t i x)
  have hnA (i : ℕ) (x : Vec d) : 0 ≤ A i x := mul_nonneg (cutoff_nonneg i x) (hnP x)
  have hnB (i : ℕ) (x : Vec d) : 0 ≤ B i x := mul_nonneg (hn x) (orbit_cutoff_nonneg R t i x)
  have hAlim : Tendsto (fun i => ∫⁻ x, ENNReal.ofReal (A i x)) atTop
      (𝓝 (∫⁻ x, ENNReal.ofReal (P x))) := by
    apply lintegral_tendsto_of_tendsto_of_monotone
    · exact fun i => (hiA i).aemeasurable.ennreal_ofReal
    · exact ae_of_all _ fun x i j hij =>
        ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (cutoff_mono x hij) (hnP x))
    · refine ae_of_all _ fun x => (ENNReal.continuous_ofReal.tendsto _).comp ?_
      simpa only [one_mul] using (cutoff_tendsto x).mul (tendsto_const_nhds (x := P x))
  have hBlim : Tendsto (fun i => ∫⁻ x, ENNReal.ofReal (B i x)) atTop
      (𝓝 (∫⁻ x, ENNReal.ofReal (f x))) := by
    apply lintegral_tendsto_of_tendsto_of_monotone
    · exact fun i => (hiB i).aemeasurable.ennreal_ofReal
    · exact ae_of_all _ fun x i j hij =>
        ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (orbit_cutoff_mono R t x hij) (hn x))
    · refine ae_of_all _ fun x => (ENNReal.continuous_ofReal.tendsto _).comp ?_
      simpa only [mul_one] using (tendsto_const_nhds (x := f x)).mul (orbit_cutoff_tendsto R t x)
  have heq : (∫⁻ x, ENNReal.ofReal (P x)) = ∫⁻ x, ENNReal.ofReal (f x) := by
    apply tendsto_nhds_unique hAlim
    apply hBlim.congr
    intro i
    rw [← ofReal_integral_eq_lintegral_ofReal (hiA i) (ae_of_all _ (hnA i)),
      ← ofReal_integral_eq_lintegral_ofReal (hiB i) (ae_of_all _ (hnB i))]
    exact congrArg ENNReal.ofReal (hpair (cutoff i) (cutoff_compact i)).symm
  have hfi : Integrable f volume := f.continuous.integrable_of_hasCompactSupport hf
  have hPi : Integrable P := (lintegral_ofReal_ne_top_iff_integrable
    hmP.aestronglyMeasurable (ae_of_all _ hnP)).mp (by
      rw [heq]
      exact (lintegral_ofReal_ne_top_iff_integrable hfi.1 (ae_of_all _ hn)).mpr hfi)
  refine ⟨hPi, ?_⟩
  change (∫ x, P x) = ∫ x, f x
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hnP) hPi.1,
    integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hn) hfi.1, heq]

private theorem invariant_signed {L R : PathResults.Family d} (hL : Measurable L)
    (hR : Measurable R) (t : ℝ≥0)
    (hpair : ∀ f g : Vec d →ᵇ ℝ, HasCompactSupport f → HasCompactSupport g →
      (∫ x, g x * (∫ w, f (w t) ∂(L x).toMeasure)) =
        ∫ x, f x * (∫ w, g (w t) ∂(R x).toMeasure))
    (f : Vec d →ᵇ ℝ) (hf : HasCompactSupport f) :
    Integrable (fun x => ∫ w, f (w t) ∂(L x).toMeasure) ∧
      (∫ x, (∫ w, f (w t) ∂(L x).toMeasure)) = ∫ x, f x := by
  let p : Vec d →ᵇ ℝ := f ⊔ 0
  let n : Vec d →ᵇ ℝ := -f ⊔ 0
  have hp : HasCompactSupport p := hf.mono (by
    intro x hx
    by_contra hz
    exact hx (show max (f x) 0 = 0 by rw [show f x = 0 from Function.notMem_support.mp hz, max_self]))
  have hnc : HasCompactSupport n := hf.mono (by
    intro x hx
    by_contra hz
    exact hx (show max (-f x) 0 = 0 by rw [show f x = 0 from Function.notMem_support.mp hz, neg_zero, max_self]))
  obtain ⟨hip, hep⟩ := invariant_nonneg hL hR t p hp (fun x => le_max_right _ _) (hpair p · hp ·)
  obtain ⟨hin, hen⟩ := invariant_nonneg hL hR t n hnc (fun x => le_max_right _ _) (hpair n · hnc ·)
  have hsplit (x : Vec d) : f x = p x - n x := by
    change f x = max (f x) 0 - max (-f x) 0
    by_cases h : 0 ≤ f x
    · rw [max_eq_left h, max_eq_right (neg_nonpos.mpr h), sub_zero]
    · rw [max_eq_right (le_of_not_ge h), max_eq_left (neg_nonneg.mpr (le_of_not_ge h)),
        zero_sub, neg_neg]
  have horbit (x : Vec d) : (∫ w, f (w t) ∂(L x).toMeasure) =
      (∫ w, p (w t) ∂(L x).toMeasure) - ∫ w, n (w t) ∂(L x).toMeasure := by
    rw [← integral_sub (path_test_integrable L t p x) (path_test_integrable L t n x)]
    exact integral_congr_ae (ae_of_all _ fun w => hsplit (w t))
  refine ⟨(hip.sub hin).congr (ae_of_all _ fun x => (horbit x).symm), ?_⟩
  simp_rw [horbit]
  rw [integral_sub hip hin, hep, hen, ← integral_sub
    (p.continuous.integrable_of_hasCompactSupport hp) (n.continuous.integrable_of_hasCompactSupport hnc)]
  exact integral_congr_ae (ae_of_all _ fun x => (hsplit x).symm)

/-- Lemma 7.6. Integer-discount adjoint occupations give compact transition
duality and, by monotone exhaustion, invariance of Lebesgue measure. -/
theorem duality : PathResults.dualityStmt := by
  intro d _ L R hL hR hpair t f g hf hg
  have hp := PathResults.Duality.compact_pairing hL.1 hR.1 t
    (PathResults.Duality.smooth_pairing hL.1 hR.1 hpair t)
  obtain ⟨hi, he⟩ := invariant_signed hL.1 hR.1 t hp f hf
  have hi' := invariant_signed hR.1 hL.1 t (fun a b ha hb => (hp b a hb ha).symm) g hg
  exact ⟨hi, hi'.1, hp f g hf hg, he⟩

end SpontaneousStochasticity.Deductions.Invariant
