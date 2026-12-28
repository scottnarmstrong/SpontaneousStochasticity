module

public import SpontaneousStochasticity.Exitcont.Continuity
public import SpontaneousStochasticity.Viscous.Exist.Occupation
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! # Discounted occupation at almost every concentric cube side -/

public section

namespace SpontaneousStochasticity.Killedlimit

open Filter Homogenization MarkovProcess MeasureTheory Set Viscous
open scoped BoundedContinuousFunction ENNReal Topology

noncomputable section

variable {d : ℕ}

private theorem map_tendsto_of_ae_continuousAt {ι : Type*} {l : Filter ι}
    [l.IsCountablyGenerated] {μn : ι → PathLaw d} {μ : PathLaw d}
    (hμ : Tendsto μn l (𝓝 μ)) {F : ContinuousPath (Vec d) → ℝ}
    (hF : Measurable F) (hcont : ∀ᵐ w ∂μ.toMeasure, ContinuousAt F w) :
    Tendsto (fun n => (μn n).map F) l (𝓝 (μ.map F)) := by
  apply tendsto_of_forall_isOpen_le_liminf'
  intro G hG
  rw [ProbabilityMeasure.map_apply' _ hF.aemeasurable hG.measurableSet]
  have hEq : μ.toMeasure (F ⁻¹' G) = μ.toMeasure (interior (F ⁻¹' G)) := by
    apply measure_congr
    filter_upwards [hcont] with w hw
    exact propext ⟨fun h => mem_interior_iff_mem_nhds.mpr (hw.preimage_mem_nhds (hG.mem_nhds h)),
      fun h => interior_subset h⟩
  rw [hEq]
  refine (ProbabilityMeasure.le_liminf_measure_open_of_tendsto hμ isOpen_interior).trans ?_
  refine liminf_le_liminf ?_ (by isBoundedDefault) (by isBoundedDefault)
  exact Eventually.of_forall fun n => by
    rw [ProbabilityMeasure.map_apply' _ hF.aemeasurable hG.measurableSet]
    exact measure_mono interior_subset

private theorem integral_tendsto_of_ae_continuousAt {ι : Type*} {l : Filter ι}
    [l.IsCountablyGenerated] {μn : ι → PathLaw d} {μ : PathLaw d}
    (hμ : Tendsto μn l (𝓝 μ)) {F : ContinuousPath (Vec d) → ℝ}
    (hF : Measurable F) (hcont : ∀ᵐ w ∂μ.toMeasure, ContinuousAt F w)
    {C : ℝ} (hC : 0 ≤ C) (hbound : ∀ w, ‖F w‖ ≤ C) :
    Tendsto (fun n => ∫ w, F w ∂(μn n).toMeasure) l (𝓝 (∫ w, F w ∂μ.toMeasure)) := by
  let clip : ℝ →ᵇ ℝ := BoundedContinuousFunction.mkOfBound
    ⟨fun a => max (-C) (min C a), continuous_const.max (continuous_const.min continuous_id)⟩
    (2 * C) (fun a b => by
      rw [Real.dist_eq, abs_le]
      have upper (x : ℝ) : max (-C) (min C x) ≤ C :=
        max_le (by linarith only [hC]) (min_le_left _ _)
      have lower (x : ℝ) : -C ≤ max (-C) (min C x) := le_max_left _ _
      change -(2 * C) ≤ max (-C) (min C a) - max (-C) (min C b) ∧
        max (-C) (min C a) - max (-C) (min C b) ≤ 2 * C
      exact ⟨by linarith only [lower a, upper b], by linarith only [upper a, lower b]⟩)
  have heq (w : ContinuousPath (Vec d)) : clip (F w) = F w := by
    have hw := abs_le.mp (show |F w| ≤ C from hbound w)
    change max (-C) (min C (F w)) = F w
    rw [min_eq_right hw.2, max_eq_right hw.1]
  have hintegral (ν : PathLaw d) :
      (∫ a, clip a ∂(ν.map F).toMeasure) = ∫ w, F w ∂ν.toMeasure := by
    rw [ProbabilityMeasure.toMeasure_map,
      integral_map hF.aemeasurable clip.continuous.aestronglyMeasurable]
    exact integral_congr_ae (Eventually.of_forall heq)
  simpa only [hintegral] using
    (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp
      (map_tendsto_of_ae_continuousAt hμ hF hcont)) clip

private def survival (u : ℝ≥0∞) : Set ℝ := {t | ENNReal.ofReal t < u}

private theorem measurableSet_survival (u : ℝ≥0∞) : MeasurableSet (survival u) :=
  measurableSet_lt ENNReal.measurable_ofReal measurable_const

private theorem occupation_eq_indicator (Q : Set (Vec d)) (lam : ℝ) (F : Vec d → ℝ)
    (w : ContinuousPath (Vec d)) :
    occupationIntegral Q lam F w =
      ∫ t in Ici (0 : ℝ), (survival (ContinuousPath.exitTime Q w)).indicator
        (fun s => Real.exp (-lam * s) * F (w (Real.toNNReal s))) t := by
  rw [setIntegral_indicator (measurableSet_survival _), occupationIntegral]
  rfl

private theorem integrable_discount {lam : ℝ} (h : 0 < lam) :
    IntegrableOn (fun t : ℝ => Real.exp (-lam * t)) (Ici 0) := by
  rw [IntegrableOn, Measure.restrict_congr_set Ioi_ae_eq_Ici.symm]
  exact integrableOn_exp_mul_Ioi (neg_neg_of_pos h) _

/-- Discounted occupations of bounded data have a pathwise bound independent of the exit time. -/
theorem killedlimit_norm_occupation_le (Q : Set (Vec d)) {lam : ℝ} (h : 0 < lam)
    (F : Vec d →ᵇ ℝ) (w : ContinuousPath (Vec d)) :
    ‖occupationIntegral Q lam F w‖ ≤ ‖F‖ / lam := by
  rw [occupation_eq_indicator]
  refine (norm_integral_le_of_norm_le ((integrable_discount h).mul_const ‖F‖)
    (Eventually.of_forall fun t => ?_)).trans_eq ?_
  · by_cases ht : t ∈ survival (ContinuousPath.exitTime Q w)
    · rw [indicator_of_mem ht, norm_mul, Real.norm_eq_abs, abs_of_nonneg (Real.exp_pos _).le]
      exact mul_le_mul_of_nonneg_left (F.norm_coe_le_norm _) (Real.exp_pos _).le
    · rw [indicator_of_notMem ht, norm_zero]
      exact mul_nonneg (Real.exp_pos _).le (norm_nonneg _)
  · rw [integral_mul_const, Measure.restrict_congr_set Ioi_ae_eq_Ici.symm,
      integral_exp_mul_Ioi (neg_neg_of_pos h) 0]
    simp [div_eq_mul_inv, mul_comm]

/-- Discounted occupation of bounded continuous data is Borel measurable on path space. -/
theorem killedlimit_measurable_occupation (Q : Set (Vec d)) (hQ : IsOpen Q)
    (lam : ℝ) (F : Vec d →ᵇ ℝ) :
    Measurable (occupationIntegral Q lam F) := by
  let S : Set (ContinuousPath (Vec d) × ℝ) :=
    {p | ENNReal.ofReal p.2 < ContinuousPath.exitTime Q p.1}
  have hS : MeasurableSet S := measurableSet_lt
    (ENNReal.measurable_ofReal.comp measurable_snd)
    ((ContinuousPath.measurable_exitTime Q hQ).comp measurable_fst)
  have hG : Continuous (fun p : ContinuousPath (Vec d) × ℝ =>
      Real.exp (-lam * p.2) * F (p.1 (Real.toNNReal p.2))) :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_snd)).mul
      (F.continuous.comp (continuous_eval.comp
        (continuous_fst.prodMk (continuous_real_toNNReal.comp continuous_snd))))
  have hEq : occupationIntegral Q lam F = fun w => ∫ t in Ici (0 : ℝ),
      S.indicator (fun p => Real.exp (-lam * p.2) * F (p.1 (Real.toNNReal p.2))) (w, t) :=
    funext (occupation_eq_indicator Q lam F)
  rw [hEq]
  exact ((hG.measurable.indicator hS).stronglyMeasurable.integral_prod_right'
    (ν := volume.restrict (Ici (0 : ℝ)))).measurable

private theorem ae_ne_survival_threshold (u : ℝ≥0∞) :
    ∀ᵐ t : ℝ ∂volume.restrict (Ici 0), ENNReal.ofReal t ≠ u := by
  by_cases hu : u = ⊤
  · exact Eventually.of_forall fun t => hu ▸ ENNReal.ofReal_ne_top
  · filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ici,
      (volume.restrict (Ici (0 : ℝ))).ae_ne u.toReal] with t ht hne
    exact fun h => hne (by rw [← h, ENNReal.toReal_ofReal ht])

/-- Dominated convergence for strict discounted occupations under path and lifetime convergence. -/
theorem killedlimit_occupation_tendsto {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]
    {Qn : ι → Set (Vec d)} {Q : Set (Vec d)}
    {wn : ι → ContinuousPath (Vec d)} {w : ContinuousPath (Vec d)}
    (hw : Tendsto wn l (𝓝 w))
    (hτ : Tendsto (fun n => ContinuousPath.exitTime (Qn n) (wn n)) l
      (𝓝 (ContinuousPath.exitTime Q w))) {lam : ℝ} (hlam : 0 < lam) (F : Vec d →ᵇ ℝ) :
    Tendsto (fun n => occupationIntegral (Qn n) lam F (wn n)) l
      (𝓝 (occupationIntegral Q lam F w)) := by
  simp only [occupation_eq_indicator]
  apply tendsto_integral_filter_of_dominated_convergence
    (fun t => Real.exp (-lam * t) * ‖F‖)
  · exact Eventually.of_forall fun n =>
      (((Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
        (F.continuous.comp ((wn n).continuous.comp continuous_real_toNNReal))).measurable.indicator
        (measurableSet_survival _)).aestronglyMeasurable
  · refine Eventually.of_forall fun n => Eventually.of_forall fun t => ?_
    by_cases ht : t ∈ survival (ContinuousPath.exitTime (Qn n) (wn n))
    · rw [indicator_of_mem ht, norm_mul, Real.norm_eq_abs, abs_of_nonneg (Real.exp_pos _).le]
      exact mul_le_mul_of_nonneg_left (F.norm_coe_le_norm _) (Real.exp_pos _).le
    · rw [indicator_of_notMem ht, norm_zero]
      exact mul_nonneg (Real.exp_pos _).le (norm_nonneg _)
  · exact (integrable_discount hlam).mul_const _
  · filter_upwards [ae_ne_survival_threshold (ContinuousPath.exitTime Q w)] with t ht
    rcases lt_or_gt_of_ne ht with h | h
    · rw [indicator_of_mem (show t ∈ survival (ContinuousPath.exitTime Q w) from h)]
      have hF : Tendsto (fun n => F (wn n (Real.toNNReal t))) l (𝓝 (F (w (Real.toNNReal t)))) :=
        (F.continuous.continuousAt.comp (continuous_eval_const _).continuousAt).tendsto.comp hw
      refine (tendsto_const_nhds.mul hF).congr' ?_
      filter_upwards [hτ.eventually (Ioi_mem_nhds h)] with n hn
      rw [indicator_of_mem (show t ∈ survival (ContinuousPath.exitTime (Qn n) (wn n)) from hn)]
    · rw [indicator_of_notMem (show t ∉ survival (ContinuousPath.exitTime Q w) from h.not_gt)]
      refine (tendsto_const_nhds (x := (0 : ℝ))).congr' ?_
      filter_upwards [hτ.eventually (Iio_mem_nhds h)] with n hn
      rw [indicator_of_notMem (show t ∉ survival (ContinuousPath.exitTime (Qn n) (wn n))
        from (show ContinuousPath.exitTime (Qn n) (wn n) < ENNReal.ofReal t from hn).not_gt)]

/-- At almost every positive side, expected discounted occupation converges under weak convergence
of the path laws. The exceptional set is allowed to depend on the limiting law. -/
theorem killedlimit_good_sides {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]
    {μn : ι → PathLaw d} {μ : PathLaw d} (hμ : Tendsto μn l (𝓝 μ)) (z : Vec d)
    {lam : ℝ} (hlam : 0 < lam) (F : Vec d →ᵇ ℝ) :
    ∀ᵐ r : ℝ ∂volume.restrict (Ioi 0),
      Tendsto (fun n => ∫ w, occupationIntegral (openCube z r) lam F w ∂(μn n).toMeasure) l
        (𝓝 (∫ w, occupationIntegral (openCube z r) lam F w ∂μ.toMeasure)) := by
  filter_upwards [Exitcont.ae_continuousAt_cube_exitTime_and_stop μ z] with r hr
  have hopen : IsOpen (openCube z r) := isOpen_set_pi finite_univ (fun _ _ => isOpen_Ioo)
  refine integral_tendsto_of_ae_continuousAt hμ (killedlimit_measurable_occupation _ hopen lam F)
    ?_ (div_nonneg (norm_nonneg _) hlam.le) (killedlimit_norm_occupation_le _ hlam F)
  filter_upwards [hr] with w hw
  exact killedlimit_occupation_tendsto continuousAt_id.tendsto hw.1.tendsto hlam F

end

end SpontaneousStochasticity.Killedlimit
