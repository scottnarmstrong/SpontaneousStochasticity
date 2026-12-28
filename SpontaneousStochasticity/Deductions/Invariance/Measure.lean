module

public import SpontaneousStochasticity.Interfaces.Invariance
public import SpontaneousStochasticity.Interfaces.Markov
import SpontaneousStochasticity.Markov.PathRestart
import SpontaneousStochasticity.Interfaces.Markov
import MarkovProcess.Continuity.DenseTimeContinuousExtension
import MarkovProcess.Path.Stopping
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Measure.HasOuterApproxClosedProd
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.NNReal
import Mathlib.MeasureTheory.Measure.GiryMonad
import Mathlib.Topology.Order.MonotoneConvergence

/-! # Characterizing the invariant measure by compact tests -/

public section

namespace SpontaneousStochasticity.Deductions.Invariance

open Filter Homogenization MarkovProcess MeasureTheory Set
open Interfaces.Invariance Interfaces.Markov
open scoped BoundedContinuousFunction CompactlySupported ENNReal NNReal Topology

noncomputable section

variable {d : ℕ}

/-- Expected value of a bounded continuous test at a fixed time. -/
@[expose] def observe (L : Vec d → PathLaw d) (t : ℝ≥0) (f : Vec d →ᵇ ℝ) (x : Vec d) : ℝ :=
  ∫ w, f (w t) ∂(L x).toMeasure

theorem measurable_observe {L : Vec d → PathLaw d} (hL : Measurable L) (t : ℝ≥0)
    (f : Vec d →ᵇ ℝ) : Measurable (observe L t f) := by
  let Q := Markov.selectedPathKernel L hL
  exact ((f.continuous.comp (ContinuousPath.continuous_eval t)).stronglyMeasurable.integral_kernel
    (κ := Q)).measurable

theorem observe_norm_le (L : Vec d → PathLaw d) (t : ℝ≥0) (f : Vec d →ᵇ ℝ) (x : Vec d) :
    ‖observe L t f x‖ ≤ ‖f‖ := by
  simpa only [observe, probReal_univ, mul_one] using
    norm_integral_le_of_norm_le_const (μ := (L x).toMeasure) (C := ‖f‖)
      (ae_of_all _ fun w : ContinuousPath (Vec d) => f.norm_coe_le_norm (w t))

private theorem observation_integrable (P : PathLaw d) (t : ℝ≥0) (f : Vec d →ᵇ ℝ) :
    Integrable (fun w : ContinuousPath (Vec d) => f (w t)) P.toMeasure :=
  (f.compContinuous ⟨ContinuousPath.eval t, ContinuousPath.continuous_eval t⟩).integrable _

private def cutoff (n : ℕ) : Vec d →ᵇ ℝ :=
  BoundedContinuousFunction.ofNormedAddCommGroup
    (fun x => min 1 (max 0 ((n : ℝ) + 1 - ‖x‖))) (by fun_prop) 1 fun x => by
      rw [Real.norm_eq_abs, abs_of_nonneg (le_min zero_le_one (le_max_left _ _))]
      exact min_le_left _ _

private theorem cutoff_bounds (n : ℕ) (x : Vec d) : 0 ≤ cutoff n x ∧ cutoff n x ≤ 1 :=
  ⟨le_min zero_le_one (le_max_left _ _), min_le_left _ _⟩

private theorem cutoff_compact (n : ℕ) : HasCompactSupport (cutoff (d := d) n) := by
  apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : Vec d) (n + 1))
  intro x hx
  rw [Metric.mem_closedBall, dist_zero_right]
  by_contra hn
  apply hx
  change min 1 (max 0 ((n : ℝ) + 1 - ‖x‖)) = 0
  rw [max_eq_left (sub_nonpos.mpr (le_of_not_ge hn)), min_eq_right zero_le_one]

private theorem cutoff_monotone (x : Vec d) : Monotone fun n => cutoff n x :=
  fun m n h => min_le_min le_rfl (max_le_max le_rfl (by
    have hmn : (m : ℝ) ≤ n := Nat.cast_le.mpr h
    linarith only [hmn]))

private theorem cutoff_one {n : ℕ} {x : Vec d} (hx : ‖x‖ ≤ (n : ℝ)) : cutoff n x = 1 := by
  change min 1 (max 0 ((n : ℝ) + 1 - ‖x‖)) = 1
  exact min_eq_left ((by linarith only [hx] : 1 ≤ (n : ℝ) + 1 - ‖x‖).trans (le_max_right _ _))

private theorem cutoff_eventually_one (x : Vec d) : ∀ᶠ n in atTop, cutoff n x = 1 :=
  (tendsto_natCast_atTop_atTop.eventually_ge_atTop ‖x‖).mono fun _ hn => cutoff_one hn

private theorem observe_cutoff_limit (L : Vec d → PathLaw d) (t : ℝ≥0) (x : Vec d) :
    Tendsto (fun n => observe L t (cutoff n) x) atTop (𝓝 1) := by
  have he : (∫ _ : ContinuousPath (Vec d), (1 : ℝ) ∂(L x).toMeasure) = 1 := by simp
  rw [← he]
  apply tendsto_integral_of_dominated_convergence (fun _ => 1)
  · exact fun n => ((cutoff n).continuous.comp
      (ContinuousPath.continuous_eval t)).aestronglyMeasurable
  · exact integrable_const _
  · exact fun n => ae_of_all _ fun w => by
      rw [Real.norm_eq_abs, abs_of_nonneg (cutoff_bounds n (w t)).1]
      exact (cutoff_bounds n (w t)).2
  · exact ae_of_all _ fun w => tendsto_const_nhds.congr'
      ((cutoff_eventually_one (w t)).mono fun _ hn => hn.symm)

/-- Compact adjointness and conservativity give preservation of the
integral of each nonnegative compact test, by exhausting the other factor. -/
theorem compact_lintegral_of_duality {L R : Vec d → PathLaw d}
    (hL : Measurable L) (hR : Measurable R)
    (h : ∀ (t : ℝ≥0) (f g : Vec d →ᵇ ℝ), HasCompactSupport f → HasCompactSupport g →
      (∫ x, g x * observe L t f x) = ∫ x, f x * observe R t g x)
    (t : ℝ≥0) (f : Vec d →ᵇ ℝ) (hf : HasCompactSupport f) (hn : ∀ x, 0 ≤ f x) :
    (∫⁻ x, ENNReal.ofReal (observe L t f x)) = ∫⁻ x, ENNReal.ofReal (f x) := by
  let A (n : ℕ) (x : Vec d) := ENNReal.ofReal (cutoff n x * observe L t f x)
  let B (n : ℕ) (x : Vec d) := ENNReal.ofReal (f x * observe R t (cutoff n) x)
  have hP (x : Vec d) : 0 ≤ observe L t f x := integral_nonneg fun _ => hn _
  have hQ (n : ℕ) (x : Vec d) : 0 ≤ observe R t (cutoff n) x :=
    integral_nonneg fun w => (cutoff_bounds n (w t)).1
  have hAm : Monotone A := fun _ _ hmn x => ENNReal.ofReal_le_ofReal
    (mul_le_mul_of_nonneg_right (cutoff_monotone x hmn) (hP x))
  have hBm : Monotone B := fun m n hmn x => ENNReal.ofReal_le_ofReal
    (mul_le_mul_of_nonneg_left (integral_mono
      (observation_integrable (R x) t (cutoff m)) (observation_integrable (R x) t (cutoff n))
      (fun w => cutoff_monotone (w t) hmn)) (hn x))
  have hInt (g k : Vec d →ᵇ ℝ) (hg : HasCompactSupport g) {V : Vec d → PathLaw d}
      (hV : Measurable V) : Integrable (fun x => g x * observe V t k x) := by
    refine ((g.continuous.integrable_of_hasCompactSupport hg).norm.mul_const ‖k‖).mono'
      (g.continuous.measurable.mul (measurable_observe hV t k)).aestronglyMeasurable
      (ae_of_all _ fun x => ?_)
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (observe_norm_le V t k x) (norm_nonneg _)
  have he (n : ℕ) : (∫⁻ x, A n x) = ∫⁻ x, B n x := by
    unfold A B
    rw [← ofReal_integral_eq_lintegral_ofReal (hInt _ _ (cutoff_compact n) hL)
      (ae_of_all _ fun x => mul_nonneg (cutoff_bounds n x).1 (hP x)),
      ← ofReal_integral_eq_lintegral_ofReal (hInt _ _ hf hR)
      (ae_of_all _ fun x => mul_nonneg (hn x) (hQ n x))]
    exact congrArg ENNReal.ofReal (h t f (cutoff n) hf (cutoff_compact n))
  have hA (x : Vec d) : (⨆ n, A n x) = ENNReal.ofReal (observe L t f x) := by
    apply iSup_eq_of_tendsto (fun _ _ hmn => hAm hmn x)
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [cutoff_eventually_one x] with n hn'
    simp only [A, hn', one_mul]
  have hB (x : Vec d) : (⨆ n, B n x) = ENNReal.ofReal (f x) := by
    apply iSup_eq_of_tendsto (fun _ _ hmn => hBm hmn x)
    simpa only [B, Function.comp_def, mul_one] using ENNReal.continuous_ofReal.continuousAt.tendsto.comp
      (tendsto_const_nhds.mul (observe_cutoff_limit R t x) :
        Tendsto (fun n => f x * observe R t (cutoff n) x) atTop (𝓝 (f x * 1)))
  calc
    (∫⁻ x, ENNReal.ofReal (observe L t f x)) = ∫⁻ x, ⨆ n, A n x :=
      lintegral_congr fun x => (hA x).symm
    _ = ⨆ n, ∫⁻ x, A n x := lintegral_iSup (fun n =>
      ((cutoff n).continuous.measurable.mul (measurable_observe hL t f)).ennreal_ofReal) hAm
    _ = ⨆ n, ∫⁻ x, B n x := congrArg iSup (funext he)
    _ = ∫⁻ x, ⨆ n, B n x := (lintegral_iSup (fun n =>
      (f.continuous.measurable.mul (measurable_observe hR t (cutoff n))).ennreal_ofReal) hBm).symm
    _ = ∫⁻ x, ENNReal.ofReal (f x) := lintegral_congr hB

/-- Lemma 8.4(i). The measure obtained by evolving Lebesgue measure is
locally finite, and its nonnegative compact tests determine it uniquely. -/
theorem invariance_of_compact_lintegral {L : Vec d → PathLaw d} (hL : Measurable L)
    (h : ∀ (t : ℝ≥0) (f : Vec d →ᵇ ℝ), HasCompactSupport f → (∀ x, 0 ≤ f x) →
      (∫⁻ x, ENNReal.ofReal (observe L t f x)) = ∫⁻ x, ENNReal.ofReal (f x)) :
    hasDissipationLebesgueInvariance L := by
  intro t f hf
  let M := (volume : Measure (Vec d)).bind (fun x => (L x).toMeasure.map (ContinuousPath.eval t))
  have he := (ContinuousPath.continuous_eval (alpha := Vec d) t).measurable
  have hk : Measurable (fun x => (L x).toMeasure.map (ContinuousPath.eval t)) :=
    (Measure.measurable_map _ he).comp (measurable_subtype_coe.comp hL)
  have hM (a : Vec d → ℝ≥0∞) (ha : Measurable a) :
      ∫⁻ x, a x ∂M = ∫⁻ x, ∫⁻ w, a (w t) ∂(L x).toMeasure := by
    rw [Measure.lintegral_bind hk.aemeasurable ha.aemeasurable]
    exact lintegral_congr fun x => lintegral_map ha he
  have hC (a : Vec d →ᵇ ℝ) (ha : HasCompactSupport a) (hn : ∀ x, 0 ≤ a x) :
      (∫⁻ x, ENNReal.ofReal (a x) ∂M) = ∫⁻ x, ENNReal.ofReal (a x) := by
    rw [hM _ a.continuous.measurable.ennreal_ofReal]
    exact (lintegral_congr fun x => (ofReal_integral_eq_lintegral_ofReal
      (observation_integrable (L x) t a) (ae_of_all _ fun w => hn (w t))).symm).trans (h t a ha hn)
  let : IsFiniteMeasureOnCompacts M := by
    constructor
    intro K hK
    obtain ⟨R, hR⟩ := hK.isBounded.subset_ball (0 : Vec d)
    obtain ⟨n, hn⟩ := exists_nat_ge R
    calc
      M K = ∫⁻ x, K.indicator (fun _ => (1 : ℝ≥0∞)) x ∂M := by
        rw [lintegral_indicator hK.measurableSet]; simp
      _ ≤ ∫⁻ x, ENNReal.ofReal (cutoff n x) ∂M := by
        apply lintegral_mono
        intro x
        by_cases hx : x ∈ K
        · have hb : ‖x‖ < R := by simpa only [Metric.mem_ball, dist_zero_right] using hR hx
          change K.indicator (fun _ => (1 : ℝ≥0∞)) x ≤ ENNReal.ofReal (cutoff n x)
          rw [indicator_of_mem hx, cutoff_one (hb.le.trans hn), ENNReal.ofReal_one]
        · rw [indicator_of_notMem hx]
          exact bot_le
      _ = ∫⁻ x, ENNReal.ofReal (cutoff n x) :=
        hC (cutoff n) (cutoff_compact n) fun x => (cutoff_bounds n x).1
      _ < ⊤ := (lintegral_ofReal_le_lintegral_enorm _).trans_lt
        ((cutoff n).continuous.integrable_of_hasCompactSupport (cutoff_compact n)).2
  have hEq : M = volume := by
    apply Measure.ext_of_integral_eq_on_compactlySupported_nnreal
    intro a
    let b : C_c(Vec d, ℝ) := a.toReal
    have hn (x : Vec d) : 0 ≤ b x := a.toReal_nonneg x
    have hb : (∫⁻ x, ENNReal.ofReal (b x) ∂M) = ∫⁻ x, ENNReal.ofReal (b x) :=
      hC b.toBoundedContinuousFunction b.hasCompactSupport hn
    rw [← ofReal_integral_eq_lintegral_ofReal (μ := M) b.integrable (ae_of_all _ hn),
      ← ofReal_integral_eq_lintegral_ofReal (μ := volume) b.integrable (ae_of_all _ hn)] at hb
    simpa only [b, CompactlySupportedContinuousMap.toReal_apply] using
      (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg hn) (integral_nonneg hn)).mp hb
  rw [← hM f hf, hEq]

/-- The selected family's compact integral identity extends to Borel data. -/
theorem invariance_of_selected_duality {L R : Vec d → PathLaw d}
    (hL : Measurable L) (h : selectedLebesgueDuality L R) :
    hasDissipationLebesgueInvariance L := by
  apply invariance_of_compact_lintegral hL
  intro t f hf hn
  obtain ⟨hi, _, he⟩ := h t f f hf hf
  change Integrable (observe L t f) at hi
  change (∫ x, observe L t f x) = ∫ x, f x at he
  rw [← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun _ => integral_nonneg fun _ => hn _),
    ← ofReal_integral_eq_lintegral_ofReal (f.continuous.integrable_of_hasCompactSupport hf)
      (ae_of_all _ hn), he]

end

end SpontaneousStochasticity.Deductions.Invariance
