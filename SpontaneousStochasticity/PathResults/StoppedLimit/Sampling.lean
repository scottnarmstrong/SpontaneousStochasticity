module

public import SpontaneousStochasticity.PathResults.Interfaces.SelectionData
import SpontaneousStochasticity.PathResults.StoppedLimit.Process
import MarkovProcess.Path.OptionalStopping
import MarkovProcess.Trajectory.ExpectedExitTime

/-! # Optional stopping of discounted tests at an earlier exit -/

public section

namespace SpontaneousStochasticity.PathResults.StoppedLimit

open Filter Homogenization MarkovProcess MeasureTheory ProbabilityTheory Set TopologicalSpace
open scoped BoundedContinuousFunction NNReal ENNReal Distributions Topology

noncomputable section

variable {d : ℕ}

local notation "Path" => ContinuousPath (Vec d)

open ContinuousPath

variable {Q R : Opens (Vec d)} {a : ℝ} {u f : C(Vec d, ℝ)} {μ : PathLaw d}

private theorem stop_again (he : ∀ w : Path, exitTime R w ≤ exitTime Q w)
    (t : ℝ≥0) (w : Path) :
    stoppedPotentialProcess Q a u f (exitTimeTrunc R t w) w =
      stoppedPotentialProcess R a u f t w := by
  have ht : exitTimeTrunc Q (exitTimeTrunc R t w) w = exitTimeTrunc R t w := by
    apply ENNReal.coe_injective
    rw [coe_exitTimeTrunc_ennreal, coe_exitTimeTrunc_ennreal, min_eq_right
      ((min_le_left _ _).trans (he w))]
  simp only [stoppedPotentialProcess, ht]

private theorem stopped_increment (he : ∀ w : Path, exitTime R w ≤ exitTime Q w)
    {s t : ℝ≥0} (hst : s ≤ t) (w : Path) :
    stoppedPotentialProcess Q a u f (max (exitTimeTrunc R t w) s) w =
      stoppedPotentialProcess R a u f t w - stoppedPotentialProcess R a u f s w +
        stoppedPotentialProcess Q a u f s w := by
  rcases le_total (exitTime R w) (s : ℝ≥0∞) with h | h
  · have h' : exitTimeTrunc R t w = exitTimeTrunc R s w := by
      apply ENNReal.coe_injective
      rw [coe_exitTimeTrunc_ennreal, coe_exitTimeTrunc_ennreal,
        min_eq_left (h.trans (ENNReal.coe_le_coe.mpr hst)), min_eq_left h]
    rw [max_eq_right (h'.le.trans (exitTimeTrunc_le R s w)),
      ← stop_again he t w, ← stop_again he s w, h', sub_self, zero_add]
  · have h' : exitTimeTrunc R s w = s := by
      apply ENNReal.coe_injective
      rw [coe_exitTimeTrunc_ennreal, min_eq_right h]
    have h'' : s ≤ exitTimeTrunc R t w := by
      rw [← ENNReal.coe_le_coe, coe_exitTimeTrunc_ennreal]
      exact le_min h (ENNReal.coe_le_coe.mpr hst)
    rw [max_eq_left h'', stop_again he t w, ← stop_again he s w, h', sub_add_cancel]

/-- Test the earlier stopped process on a raw past event by sampling at
the later of the past time and the truncated exit on that event. -/
theorem sample_inner (ha : 0 < a) {b c : ℝ}
    (hu : ∀ y, ‖u y‖ ≤ b) (hf : ∀ y, ‖f y‖ ≤ c)
    (hm : Martingale (stoppedPotentialProcess Q a u f) canonicalFiltration μ.toMeasure)
    (he : ∀ w : Path, exitTime R w ≤ exitTime Q w)
    {s t : ℝ≥0} (hst : s ≤ t) {A : Set Path} (hA : MeasurableSet[canonicalFiltration s] A) :
    (∫ w in A, stoppedPotentialProcess R a u f t w ∂μ.toMeasure) =
      ∫ w in A, stoppedPotentialProcess R a u f s w ∂μ.toMeasure := by
  classical
  let X := stoppedPotentialProcess Q a u f
  let Y := stoppedPotentialProcess R a u f
  let T (w : Path) := if w ∈ A then max (exitTimeTrunc R t w) s else s
  have hT : IsStoppingTime canonicalFiltration (fun w => (T w : WithTop ℝ≥0)) := by
    have H := ((isStoppingTime_exitTimeTrunc _ R.isOpen t).max_const s).piecewise_of_le
      (isStoppingTime_const canonicalFiltration s) (fun _ => le_max_right _ _)
      (fun _ => le_rfl) hA
    convert H using 1
    ext w
    by_cases hw : w ∈ A <;> simp only [Set.piecewise, T, hw, ↓reduceIte, WithTop.coe_max]
  have ht (w : Path) : T w ≤ t := by
    unfold T
    split
    · exact max_le (exitTimeTrunc_le _ _ _) hst
    · exact hst
  have hb (v : ℝ≥0) : ∃ C : ℝ, ∀ r ≤ v, ∀ w, ‖X r w‖ ≤ C := by
    refine ⟨b + c * v, fun r hr w => (process_bound Q ha hu hf r w).trans ?_⟩
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (NNReal.coe_le_coe.mpr hr)
      ((norm_nonneg _).trans (hf 0)))
  have hr (w : Path) (v : ℝ≥0) : ContinuousWithinAt (fun t => X t w) (Ici v) v :=
    (process_continuous_time Q a u f w).continuousWithinAt
  have h := (integral_stoppedValue_eq_of_locallyBounded hm hb hr hT ht).trans
    (integral_stoppedValue_eq_of_locallyBounded hm hb hr (T := fun _ => s)
      (isStoppingTime_const canonicalFiltration s) (fun _ => hst)).symm
  have hAm : MeasurableSet A := canonicalFiltration.le s _ hA
  have hi (r : ℝ≥0) : Integrable (Y r) μ.toMeasure := process_integrable R ha hu hf r μ
  have heq (w : Path) : X (T w) w = A.indicator (Y t - Y s) w + X s w := by
    by_cases hw : w ∈ A
    · rw [indicator_of_mem hw, show T w = _ from ite_eq_left hw]
      exact stopped_increment he hst w
    · rw [indicator_of_notMem hw, zero_add, show T w = s from ite_eq_right hw]
  change (∫ w, X (T w) w ∂μ.toMeasure) = ∫ w, X s w ∂μ.toMeasure at h
  simp_rw [heq] at h
  rw [integral_add (((hi t).sub (hi s)).indicator hAm) (hm.integrable s),
    integral_indicator hAm, add_eq_right] at h
  simpa only [Pi.sub_apply, integral_sub (hi t).integrableOn (hi s).integrableOn,
    sub_eq_zero] using h

end

end SpontaneousStochasticity.PathResults.StoppedLimit
