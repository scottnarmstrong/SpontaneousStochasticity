module

public import SpontaneousStochasticity.Interfaces.Lpselect
import MarkovProcess.Path.ExitTime
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.Analysis.SpecificLimits.Basic

/-! # Compactness and the large-cube exit estimate for selection -/

public section

namespace SpontaneousStochasticity.LimitSelection

open Filter Homogenization MarkovProcess MeasureTheory Set
open scoped ENNReal NNReal Topology

variable {d : ℕ} (hd : 2 ≤ d) {gamma : ℝ}
  (hg : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32) (j : OmegaReg d gamma)

/-- The weak closure of the viscous laws from a compact set of starts is compact. -/
theorem isCompact_closure_viscousPathLaws
    (ht : Interfaces.Tight.viscousTightFromCompacts hd hg j)
    {K : Set (Vec d)} (hK : IsCompact K) :
    IsCompact (closure {Q : PathLaw d | ∃ (nu : Ioi (0 : ℝ)), (nu : ℝ) ≤ 1 ∧
      ∃ x ∈ K, Q = Viscous.livePathLawFor hd hg j nu x}) := by
  apply isCompact_closure_of_isTightMeasureSet
  apply isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mpr
  intro ε hε
  obtain ⟨C, hC, htail⟩ := isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mp
    (ht K hK) ε hε
  refine ⟨C, hC, ?_⟩
  rintro μ ⟨Q, ⟨nu, hnu, x, hx, rfl⟩, rfl⟩
  exact htail _ ⟨nu, hnu, x, hx, rfl⟩

/-- Every compact set of positions lies in all sufficiently large triadic cubes. -/
theorem eventually_subset_selectionCube {K : Set (Vec d)} (hK : IsCompact K) :
    ∀ᶠ M : ℕ+ in atTop, K ⊆ triadicCube d M := by
  obtain ⟨R, hR⟩ := (Metric.isBounded_iff_subset_ball 0).mp hK.isBounded
  have hp := (tendsto_pow_atTop_atTop_of_one_lt (show (1 : ℝ) < 3 by norm_num)).comp
    tendsto_PNat_val_atTop_atTop
  filter_upwards [hp.eventually_gt_atTop (2 * R)] with M hM x hx
  have hnorm : ‖x‖ < R := by simpa only [Metric.mem_ball, dist_zero_right] using hR hx
  change x ∈ openCube 0 ((3 : ℝ) ^ M.val)
  intro i _
  have hi := (norm_le_pi_norm x i).trans_lt hnorm
  change |x i| < R at hi
  change 2 * R < (3 : ℝ) ^ M.val at hM
  have hhalf : R < (3 : ℝ) ^ M.val / 2 := by linarith only [hM]
  simpa only [Set.mem_Ioo, Pi.zero_apply, zero_sub, zero_add] using abs_lt.mp (hi.trans hhalf)

/-- At each finite time the early exits from large cubes have uniformly small
probability for starts in a fixed compact set and viscosities at most one. -/
theorem eventually_selectionCube_exit_le
    (ht : Interfaces.Tight.viscousTightFromCompacts hd hg j)
    {K : Set (Vec d)} (hK : IsCompact K) (T : ℝ≥0) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∀ᶠ M : ℕ+ in atTop, ∀ (nu : Ioi (0 : ℝ)), (nu : ℝ) ≤ 1 → ∀ x ∈ K,
      (Viscous.livePathLawFor hd hg j nu x).toMeasure
        {w | ContinuousPath.exitTime (triadicCube d M) w ≤ T} ≤ ε := by
  obtain ⟨C, hC, htail⟩ := isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mp
    (ht K hK) ε hε
  let eval (p : ContinuousPath (Vec d) × ℝ≥0) : Vec d := p.1 p.2
  have htime : IsCompact (Iic T) := by
    rw [show Iic T = Icc 0 T by ext t; simp]
    exact isCompact_Icc
  have hrange : IsCompact (eval '' (C ×ˢ Iic T)) :=
    (hC.prod htime).image (continuous_eval : Continuous eval)
  filter_upwards [eventually_subset_selectionCube hrange] with M hM nu hnu x hx
  refine (measure_mono ?_).trans (htail _ ⟨nu, hnu, x, hx, rfl⟩)
  intro w hw hwC
  have hExit := (ContinuousPath.exitTime_le_iff_mem_hitsSetBy _ (triadicCube d M).isOpen T w).mp hw
  obtain ⟨s, hs⟩ := hExit
  exact hs (hM ⟨(w, s), ⟨hwC, s.property⟩, rfl⟩)

end SpontaneousStochasticity.LimitSelection
