module

public import SpontaneousStochasticity.Invariance.CubeDuality
import MarkovProcess.Path.Exhaustion
import MarkovProcess.Path.ExitTimeShift
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! # Whole-space duality by exhausting with the centered triadic cubes -/

public section

namespace SpontaneousStochasticity.Invariance

open Filter Homogenization MarkovProcess MeasureTheory Resolvent Set Viscous
open scoped BoundedContinuousFunction ENNReal NNReal Topology

variable {d : ℕ}

private theorem diss_eventually_subset_cubes {A : Set (Vec d)} (hA : Bornology.IsBounded A) :
    ∀ᶠ n : ℕ in atTop, A ⊆ openCube 0 ((3 : ℝ) ^ n) := by
  obtain ⟨R, hR⟩ := hA.subset_ball 0
  have ht := tendsto_pow_atTop_atTop_of_one_lt (show (1 : ℝ) < 3 by norm_num)
  filter_upwards [ht.eventually_ge_atTop (2 * R)] with n hn x hx
  have hxR : ‖x‖ < R := by
    simpa only [Metric.mem_ball, dist_zero_right] using hR hx
  intro i _
  have hr : R ≤ (3 : ℝ) ^ n / 2 := (le_div_iff₀ (by norm_num)).2 (by
    linarith only [hn])
  have hxabs : |x i| < (3 : ℝ) ^ n / 2 :=
    (lt_of_le_of_lt (norm_le_pi_norm x i) hxR).trans_le hr
  simpa only [Pi.zero_apply, zero_sub, zero_add, mem_Ioo] using abs_lt.mp hxabs

private theorem diss_triadic_exhaustion :
    ContinuousPath.IsOpenExhaustion (fun n : ℕ => openCube (0 : Vec d) ((3 : ℝ) ^ n)) := by
  refine ⟨fun n => (killed_openCube_domain _ ((3 : ℝ) ^ n)).isOpen, ?_, ?_⟩
  · intro m n hmn x hx i hi
    have hpow : (3 : ℝ) ^ m / 2 ≤ 3 ^ n / 2 := by
      exact div_le_div_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hmn) (by norm_num)
    have h := hx i hi
    simp only [Pi.zero_apply, zero_sub, zero_add, mem_Ioo] at h ⊢
    exact ⟨(neg_le_neg hpow).trans_lt h.1, h.2.trans_le hpow⟩
  · apply eq_univ_of_forall
    intro x
    obtain ⟨n, hn⟩ := (diss_eventually_subset_cubes (d := d)
      (Bornology.isBounded_singleton (x := x))).exists
    exact mem_iUnion.mpr ⟨n, hn (mem_singleton x)⟩

theorem diss_path_transition_top (L : Vec d → PathLaw d) (t : ℝ≥0) (f : Vec d →ᵇ ℝ)
    (x : Vec d) :
    pathTransition L ⊤ t f x (integrable_dissipation_path_transition L ⊤ t f x) =
      ∫ w, f (w t) ∂(L x).toMeasure := by
  have h (w : ContinuousPath (Vec d)) : ContinuousPath.exitTime (univ : Set (Vec d)) w = ⊤ :=
    (ContinuousPath.exitTime_eq_top_iff _ _).mpr (fun _ => mem_univ _)
  have he : {w : ContinuousPath (Vec d) |
      (t : ℝ≥0∞) < ContinuousPath.exitTime (univ : Set (Vec d)) w} = univ :=
    eq_univ_of_forall (fun w => by rw [mem_ofPred_eq, h]; exact ENNReal.coe_lt_top)
  change (∫ w in {u : ContinuousPath (Vec d) |
    (t : ℝ≥0∞) < ContinuousPath.exitTime (univ : Set (Vec d)) u}, f (w t) ∂(L x).toMeasure) = _
  rw [he, Measure.restrict_univ]

private theorem diss_tendsto_triadic_pairing (L : Vec d → PathLaw d) (hL : Measurable L)
    (t : ℝ≥0) (f g : Vec d →ᵇ ℝ) (hg : HasCompactSupport g) :
    Tendsto (fun n : ℕ => let G : TopologicalSpace.Opens (Vec d) :=
        ⟨openCube 0 ((3 : ℝ) ^ n), (killed_openCube_domain _ _).isOpen⟩
      ∫ x in (G : Set (Vec d)), g x * pathTransition L G t f x
        (integrable_dissipation_path_transition L G t f x))
      atTop (𝓝 (∫ x, g x * ∫ w, f (w t) ∂(L x).toMeasure)) := by
  let G (n : ℕ) : TopologicalSpace.Opens (Vec d) :=
    ⟨openCube 0 ((3 : ℝ) ^ n), (killed_openCube_domain _ _).isOpen⟩
  let T (n : ℕ) (x : Vec d) := pathTransition L (G n) t f x
    (integrable_dissipation_path_transition L (G n) t f x)
  let F (n : ℕ) (x : Vec d) := g x * T n x
  have hF (n : ℕ) : Measurable (F n) := g.continuous.measurable.mul
    ((measurable_dissipation_path_transition L hL (G n) f).comp
      (measurable_const.prodMk measurable_id))
  have hT (x : Vec d) : Tendsto (fun n => T n x) atTop
      (𝓝 (∫ w, f (w t) ∂(L x).toMeasure)) := by
    let S (n : ℕ) := {w : ContinuousPath (Vec d) | (t : ℝ≥0∞) < ContinuousPath.exitTime (G n) w}
    have hS (n : ℕ) : MeasurableSet (S n) :=
      ContinuousPath.measurableSet_lt_exitTime ((G n : TopologicalSpace.Opens (Vec d)) : Set (Vec d))
        (G n).isOpen t
    have he (n : ℕ) : T n x = ∫ w, (S n).indicator (fun u => f (u t)) w ∂(L x).toMeasure := by
      change (∫ w in S n, _ ∂(L x).toMeasure) = _
      rw [← integral_indicator (hS n)]
    simp_rw [he]
    apply tendsto_integral_of_dominated_convergence (fun _ => ‖f‖)
    · exact fun n => ((f.continuous.measurable.comp
        (ContinuousPath.continuous_eval t).measurable).indicator (hS n)).aestronglyMeasurable
    · exact integrable_const _
    · intro n
      refine ae_of_all _ fun w => ?_
      by_cases hw : w ∈ S n
      · rw [indicator_of_mem hw]
        exact f.norm_coe_le_norm _
      · rw [indicator_of_notMem hw, norm_zero]
        exact norm_nonneg _
    · refine ae_of_all _ fun w => (tendsto_const_nhds (x := f (w t))).congr' ?_
      filter_upwards [diss_triadic_exhaustion.eventually_lt_exitTime w t] with n hn
      exact (indicator_of_mem (show w ∈ S n from hn) (fun u => f (u t))).symm
  have hlim : Tendsto (fun n => ∫ x, F n x) atTop
      (𝓝 (∫ x, g x * ∫ w, f (w t) ∂(L x).toMeasure)) := by
    apply tendsto_integral_of_dominated_convergence (fun x => ‖g x‖ * ‖f‖)
    · exact fun n => (hF n).aestronglyMeasurable
    · exact (g.continuous.integrable_of_hasCompactSupport hg).norm.mul_const _
    · intro n
      refine ae_of_all _ fun x => ?_
      change ‖g x * T n x‖ ≤ _
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (norm_dissipation_path_transition_le L (G n) t f x)
        (norm_nonneg _)
    · exact ae_of_all _ fun x => tendsto_const_nhds.mul (hT x)
  apply hlim.congr'
  filter_upwards [diss_eventually_subset_cubes hg.isBounded] with n hn
  change (∫ x, F n x) = ∫ x in (G n : Set (Vec d)), F n x
  rw [← integral_indicator (G n).isOpen.measurableSet]
  apply integral_congr_ae (ae_of_all _ fun x => ?_)
  by_cases hx : x ∈ G n
  · exact (indicator_of_mem hx _).symm
  · have hzero : g x = 0 := by
      by_contra h
      exact hx (hn (subset_closure (show x ∈ Function.support g from h)))
    rw [indicator_of_notMem hx]
    change g x * T n x = 0
    rw [hzero, zero_mul]

/-- The compact-test adjoint pairing for the viscous duality. -/
theorem diss_viscous_duality_compact_pairing (hd : 2 ≤ d) {gamma : ℝ}
    (hg : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32) (j : OmegaReg d gamma)
    (nu : Set.Ioi (0 : ℝ)) (t : ℝ≥0) (f g : Vec d →ᵇ ℝ)
    (hf : HasCompactSupport f) (hg' : HasCompactSupport g) :
    let L := livePathLawFor hd hg j nu
    let L' := livePathLawFor hd hg (killedNegateSample j) nu
    (∫ x, g x * ∫ w, f (w t) ∂(L x).toMeasure) =
      ∫ x, f x * ∫ w, g (w t) ∂(L' x).toMeasure := by
  dsimp only
  let L := livePathLawFor hd hg j nu
  let L' := livePathLawFor hd hg (killedNegateSample j) nu
  obtain ⟨_, hL⟩ := (livePathLawFor_isViscousPathFamily hd hg j nu).1
  obtain ⟨_, hL'⟩ := (livePathLawFor_isViscousPathFamily hd hg (killedNegateSample j) nu).1
  have hF := diss_tendsto_triadic_pairing L hL.1 t f g hg'
  have hH := diss_tendsto_triadic_pairing L' hL'.1 t g f hf
  apply tendsto_nhds_unique hF (hH.congr' ?_)
  filter_upwards [diss_eventually_subset_cubes hf.isBounded,
    diss_eventually_subset_cubes hg'.isBounded] with n hn hng
  exact (diss_killed_cube_duality hd hg j nu 0 (pow_pos (by norm_num) n) t f g hn hng).symm

end SpontaneousStochasticity.Invariance
