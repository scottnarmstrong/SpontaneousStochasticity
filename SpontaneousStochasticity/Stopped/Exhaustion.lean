module

public import SpontaneousStochasticity.Statements.Defs.TriadicCube
public import SpontaneousStochasticity.Statements.Defs.PathLaw
public import MarkovProcess.Path.ExitTime
import MarkovProcess.Path.ExitTimeShift
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! # Exhaustion of continuous paths on bounded time intervals -/

public section

namespace SpontaneousStochasticity.Stopped

open Homogenization MarkovProcess MeasureTheory Set Filter
open scoped ENNReal NNReal Topology

noncomputable section

variable {d : ℕ}

private theorem stopped_mem_cube_of_norm_lt (M : ℕ+) (y : Vec d)
    (hy : ‖y‖ < (3 : ℝ) ^ M.val / 2) :
    y ∈ (triadicCube d M : Set (Vec d)) := by
  change y ∈ openCube 0 ((3 : ℝ) ^ M.val)
  intro i _
  have hi : |y i| ≤ ‖y‖ := (Real.norm_eq_abs _).symm.trans_le (norm_le_pi_norm y i)
  simpa only [Pi.zero_apply, zero_sub, zero_add, mem_Ioo] using abs_lt.mp (hi.trans_lt hy)

/-- Each continuous path survives a fixed horizon in every sufficiently large cube. -/
theorem stopped_eventually_survives (w : ContinuousPath (Vec d)) (t : ℝ≥0) :
    ∀ᶠ n : ℕ in atTop,
      (t : ℝ≥0∞) < ContinuousPath.exitTime (triadicCube d (n.succPNat) : Set (Vec d)) w := by
  have hc : IsCompact ((fun s : ℝ≥0 => w s) '' Icc 0 t) := isCompact_Icc.image w.continuous
  obtain ⟨r, hr⟩ := hc.isBounded.exists_norm_le
  have hp := tendsto_pow_atTop_atTop_of_one_lt (show (1 : ℝ) < 3 by norm_num)
  have he : ∀ᶠ n : ℕ in atTop, 2 * r < (3 : ℝ) ^ (n.succPNat).val :=
    (hp.comp (tendsto_add_atTop_nat 1)).eventually (eventually_gt_atTop (2 * r))
  filter_upwards [he] with n hn
  apply lt_of_not_ge
  intro hex
  obtain ⟨s, hs⟩ := (ContinuousPath.exitTime_le_iff_mem_hitsSetBy _
    (triadicCube d (n.succPNat)).isOpen t w).mp hex
  apply hs
  have hs' : w s.1 ∈ (fun s : ℝ≥0 => w s) '' Icc 0 t := ⟨s.1, ⟨zero_le, s.2⟩, rfl⟩
  apply stopped_mem_cube_of_norm_lt
  exact (hr _ hs').trans_lt (by linarith only [hn])

/-- Every starting point lies in all sufficiently large cubes of the exhaustion. -/
theorem stopped_eventually_start_mem (x : Vec d) :
    ∀ᶠ n : ℕ in atTop, x ∈ (triadicCube d (n.succPNat) : Set (Vec d)) := by
  let w : ContinuousPath (Vec d) := ⟨fun _ => x, continuous_const⟩
  filter_upwards [stopped_eventually_survives w 0] with n hn
  exact ContinuousPath.mem_of_lt_exitTime (triadicCube d (n.succPNat) : Set (Vec d)) w 0 hn

/-- Bounded observations converge in mean when the survival indicator is removed by cube exhaustion. -/
theorem stopped_integral_tendsto_unrestricted (law : PathLaw d) (t : ℝ≥0)
    {G : ContinuousPath (Vec d) → ℝ} (hG : Measurable G) {b : ℝ} (hb : 0 ≤ b)
    (hGb : ∀ w, ‖G w‖ ≤ b) :
    Tendsto (fun n : ℕ =>
      ∫ w in {w | (t : ℝ≥0∞) < ContinuousPath.exitTime (triadicCube d (n.succPNat) : Set _) w},
        G w ∂law.toMeasure) atTop (𝓝 (∫ w, G w ∂law.toMeasure)) := by
  let S (n : ℕ) := {w : ContinuousPath (Vec d) |
    (t : ℝ≥0∞) < ContinuousPath.exitTime (triadicCube d (n.succPNat) : Set _) w}
  have hS (n : ℕ) : MeasurableSet (S n) := ContinuousPath.measurableSet_lt_exitTime
    (triadicCube d n.succPNat : Set (Vec d)) (triadicCube d n.succPNat).isOpen t
  change Tendsto (fun n => ∫ w in S n, G w ∂law.toMeasure) atTop _
  simp_rw [← integral_indicator (hS _)]
  refine tendsto_integral_filter_of_norm_le_const
    (Eventually.of_forall fun n => (hG.indicator (hS n)).aestronglyMeasurable)
    ⟨b, Eventually.of_forall fun n => ae_of_all _ fun w => ?_⟩ (ae_of_all _ fun w => ?_)
  · classical
    by_cases hw : w ∈ S n
    · simpa only [indicator_of_mem hw] using hGb w
    · simpa only [indicator_of_notMem hw, norm_zero] using hb
  · apply tendsto_const_nhds.congr'
    filter_upwards [stopped_eventually_survives w t] with n hn
    exact (indicator_of_mem (show w ∈ S n from hn) G).symm

end

end SpontaneousStochasticity.Stopped
