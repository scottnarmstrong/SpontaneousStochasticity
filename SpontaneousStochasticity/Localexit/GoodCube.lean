module

public import SpontaneousStochasticity.Statements.Defs.OpenCube
public import SpontaneousStochasticity.Statements.Defs.PathLaw
public import Homogenization.Ambient.Euclidean
public import MarkovProcess.Lifetime.ExitTime
public import MarkovProcess.Path.Shift
import MarkovProcess.Path.ExitTimeShift

/-! # The two window-hit conditions on a good unit cube -/

public section

namespace SpontaneousStochasticity.Localexit

open Homogenization MarkovProcess MeasureTheory
open scoped ENNReal NNReal

variable {d : ℕ}

/-- The closed Euclidean ball of radius (1/32) used at the start and target. -/
@[expose] def goodCubeBall (y : Vec d) : Set (Vec d) :=
  {x | euclideanDist x y ≤ 1 / 32}

theorem isClosed_goodCubeBall (y : Vec d) : IsClosed (goodCubeBall y) := by
  apply isClosed_le _ continuous_const
  simp_rw [euclideanDist_eq_norm_sub_ofVec]
  fun_prop

/-- First visit to the target at or after the lower endpoint, with infinity for no visit. -/
@[expose] noncomputable def goodCubeFirstVisit (a : ℝ≥0) (F : Set (Vec d))
    (w : ContinuousPath (Vec d)) : ℝ≥0∞ :=
  (a : ℝ≥0∞) + ContinuousPath.exitTime Fᶜ (w.shift a)

theorem goodCubeFirstVisit_le_of_mem {a t : ℝ≥0} {F : Set (Vec d)}
    {w : ContinuousPath (Vec d)} (hat : a ≤ t) (ht : w t ∈ F) :
    goodCubeFirstVisit a F w ≤ (t : ℝ≥0∞) := by
  have hadd : a + (t - a) = t := add_tsub_cancel_of_le hat
  have h := ContinuousPath.exitTime_le_of_notMem Fᶜ (w.shift a) (t - a) (by
    simpa only [ContinuousPath.shift_apply, hadd, Set.notMem_compl_iff] using ht)
  simpa only [goodCubeFirstVisit, ← ENNReal.coe_add, hadd] using add_le_add_right h (a : ℝ≥0∞)

/-- The path reaches the target during the window and strictly before leaving the cube. -/
@[expose] def goodCubeWindowEvent (a b : ℝ≥0) (U F : Set (Vec d)) :
    Set (ContinuousPath (Vec d)) :=
  {w | goodCubeFirstVisit a F w ≤ (b : ℝ≥0∞) ∧
       goodCubeFirstVisit a F w < ContinuousPath.exitTime U w}

theorem measurable_goodCubeFirstVisit (a : ℝ≥0) {F : Set (Vec d)} (hF : IsClosed F) :
    Measurable (goodCubeFirstVisit a F) :=
  measurable_const.add ((ContinuousPath.measurable_exitTime _ hF.isOpen_compl).comp
    (ContinuousPath.continuous_shift_fixed a).measurable)

theorem measurableSet_goodCubeWindowEvent (a b : ℝ≥0) {U F : Set (Vec d)}
    (hU : IsOpen U) (hF : IsClosed F) :
    MeasurableSet (goodCubeWindowEvent a b U F) :=
  (measurableSet_le (measurable_goodCubeFirstVisit a hF) measurable_const).inter
    (measurableSet_lt (measurable_goodCubeFirstVisit a hF)
      (ContinuousPath.measurable_exitTime U hU))

/-- The window event is equivalent to an actual visit within the time constraints. -/
theorem mem_goodCubeWindowEvent_iff {a b : ℝ≥0} {U F : Set (Vec d)}
    (hF : IsClosed F) (w : ContinuousPath (Vec d)) :
    w ∈ goodCubeWindowEvent a b U F ↔
      ∃ t : ℝ≥0, a ≤ t ∧ t ≤ b ∧ (t : ℝ≥0∞) < ContinuousPath.exitTime U w ∧ w t ∈ F := by
  constructor
  · rintro ⟨hb, hU⟩
    let r := ContinuousPath.exitTime Fᶜ (w.shift a)
    have hr : r ≠ ⊤ := by
      intro hr
      have h := hb
      change (a : ℝ≥0∞) + r ≤ (b : ℝ≥0∞) at h
      rw [hr, add_top, top_le_iff] at h
      exact ENNReal.coe_ne_top h
    obtain ⟨s, hs⟩ := (ContinuousPath.exitTime_le_iff_mem_hitsSetBy Fᶜ hF.isOpen_compl
      r.toNNReal (w.shift a)).mp (by rw [ENNReal.coe_toNNReal hr])
    have hsr : (s.1 : ℝ≥0∞) ≤ r :=
      (ENNReal.coe_le_coe.mpr s.2).trans_eq (ENNReal.coe_toNNReal hr)
    have hvisit : ((a + s.1 : ℝ≥0) : ℝ≥0∞) ≤ goodCubeFirstVisit a F w := by
      rw [ENNReal.coe_add, goodCubeFirstVisit]
      exact add_le_add_right hsr _
    exact ⟨a + s.1, le_self_add, ENNReal.coe_le_coe.mp (hvisit.trans hb),
      hvisit.trans_lt hU, by simpa only [ContinuousPath.shift_apply, compl_compl] using hs⟩
  · rintro ⟨t, hat, htb, htU, htF⟩
    have h := goodCubeFirstVisit_le_of_mem hat htF
    exact ⟨h.trans (ENNReal.coe_le_coe.mpr htb), h.trans_lt htU⟩

/-- Both target shifts in §9.2 satisfy the same hit bound for every central start. -/
@[expose] def IsGoodCube (L : Vec d → PathLaw d) (D : ℝ) (y e : Vec d)
    (delta₁ delta₂ p₀ : ℝ) : Prop :=
  ∀ x ∈ goodCubeBall y, ∀ ξ ∈ ({0, (1 / 8 : ℝ) • e} : Set (Vec d)),
    ENNReal.ofReal p₀ ≤ (L x).toMeasure
      (goodCubeWindowEvent (Real.toNNReal (delta₁ / D)) (Real.toNNReal (delta₂ / D))
        (openCube y 1) (goodCubeBall (y + ξ)))

end SpontaneousStochasticity.Localexit
