module

public import Algsuperdiff.Process.Trajectory.HitExitChaining
public import SpontaneousStochasticity.Statements.Defs.PathLaw

/-!
# Number of completed cell restarts before an exit

The first completed intervals account for at most the overlap bound per
interval. A further visit before the terminal exit starts a cycle that
completes by that exit, because its outer cube is contained in the domain.
-/

public section

namespace SpontaneousStochasticity.Goodexit

open Homogenization MarkovProcess Set
open Algsuperdiff.Process.ContinuousPath
open scoped ENNReal NNReal

variable {d : ℕ}

private theorem exit_hitExit_finish_of_visit
    (V V' : ℕ → Set (Vec d)) (U : Set (Vec d)) (hV' : ∀ i, V' i ⊆ U)
    (w : ContinuousPath (Vec d)) (a t T : NNReal)
    (hat : a ≤ t) (htT : t ≤ T) (hvisit : w t ∈ ⋃ i, V i)
    (hout : w T ∉ U) :
    (a : ℝ≥0∞) + hitExitTime V V' (ContinuousPath.shift a w) ≤ (T : ℝ≥0∞) := by
  let v := ContinuousPath.shift a w
  let D := ⋃ i, V i
  let H := hitTime D v
  have htvisit : v (t - a) ∈ D := by
    change w (a + (t - a)) ∈ D
    rw [add_tsub_cancel_of_le hat]
    exact hvisit
  have hH : H ≤ ((t - a : NNReal) : ℝ≥0∞) :=
    ContinuousPath.exitTime_le_of_notMem Dᶜ v (t - a) (by simpa only [mem_compl_iff, not_not])
  have hHfin := ne_of_lt (hH.trans_lt ENNReal.coe_lt_top)
  let b := H.toNNReal
  have hb : (b : ℝ≥0∞) = H := ENNReal.coe_toNNReal hHfin
  have habt : a + b ≤ t := by
    have := ENNReal.coe_le_coe.1 (hb ▸ hH)
    exact (add_le_add_right this a).trans_eq (add_tsub_cancel_of_le hat)
  let i := familyIndex V (v b)
  have he : ContinuousPath.shift b v (T - (a + b)) ∉ V' i := by
    intro hv
    apply hout
    have h := hV' i hv
    change w (a + (b + (T - (a + b)))) ∈ U at h
    rwa [← add_assoc, add_tsub_cancel_of_le (habt.trans htT)] at h
  have hτ := ContinuousPath.exitTime_le_of_notMem (V' i) (ContinuousPath.shift b v)
    (T - (a + b)) he
  have hclock : H.untopD 0 = b := by rw [← hb]; rfl
  change (a : ℝ≥0∞) + (H + ContinuousPath.exitTime (V' (familyIndex V (v (H.untopD 0))))
    (ContinuousPath.shift (H.untopD 0) v)) ≤ (T : ℝ≥0∞)
  rw [hclock, ← hb]
  calc
    _ ≤ (a : ℝ≥0∞) + ((b : ℝ≥0∞) + ((T - (a + b) : NNReal) : ℝ≥0∞)) :=
      add_le_add_right (add_le_add_right hτ _) _
    _ = _ := by
      rw [← ENNReal.coe_add, ← ENNReal.coe_add, ← add_assoc,
        add_tsub_cancel_of_le (habt.trans htT)]

/-- If the first cycles can account for fewer visits than the path makes,
there is one more completed cycle before the terminal exit. -/
theorem exit_restart_count (V V' : ℕ → Set (Vec d)) (U : Set (Vec d)) (hU : IsOpen U)
    (hV' : ∀ i, V' i ⊆ U) (w : ContinuousPath (Vec d)) (hstart : w 0 ∈ U)
    (K D N : ℕ)
    (hoverlap : ∀ i, ∃ s : Finset ℕ,
      s.card ≤ K ∧ ∀ j, (V j ∩ V' i).Nonempty → j ∈ s)
    (hvisits : ∃ s : Finset ℕ, D ≤ s.card ∧ ∀ i ∈ s,
      ∃ t : NNReal, (t : ℝ≥0∞) < ContinuousPath.exitTime U w ∧ w t ∈ V i)
    (hcount : N * K < D) :
    iteratedStoppingTime (hitExitTime V V') (N + 1) w ≤ ContinuousPath.exitTime U w := by
  classical
  by_cases hfin : ContinuousPath.exitTime U w = ⊤
  · rw [hfin]
    exact le_top
  let T := (ContinuousPath.exitTime U w).toNNReal
  let A := iteratedStoppingTime (hitExitTime V V') N w
  obtain ⟨visit, hvisitCard, hvisit⟩ := hvisits
  obtain ⟨covered, hcoveredCard, hcovered⟩ :=
    visited_before_iterated_subset V V' K hoverlap N w
  have hnsub : ¬ visit ⊆ covered := fun he =>
    (not_le_of_gt hcount) (hvisitCard.trans ((Finset.card_le_card he).trans hcoveredCard))
  obtain ⟨i, hi, hi'⟩ := Finset.not_subset.mp hnsub
  obtain ⟨t, ht, hcell⟩ := hvisit i hi
  have hAt : A ≤ (t : ℝ≥0∞) := le_of_not_gt (fun h => hi' (hcovered i ⟨t, h, hcell⟩))
  have hAfin := ne_of_lt (hAt.trans_lt ENNReal.coe_lt_top)
  let a := A.toNNReal
  have ha : (a : ℝ≥0∞) = A := ENNReal.coe_toNNReal hAfin
  have hT : (T : ℝ≥0∞) = ContinuousPath.exitTime U w := ENNReal.coe_toNNReal hfin
  have hout : w T ∉ U := by
    have hfront := ContinuousPath.coordinate_exitTime_mem_frontier U hU w hstart hfin
    rw [frontier, hU.interior_eq] at hfront
    exact hfront.2
  have h := exit_hitExit_finish_of_visit V V' U hV' w a t T (ENNReal.coe_le_coe.1 (ha ▸ hAt))
    (ENNReal.coe_le_coe.1 (hT ▸ ht.le)) (mem_iUnion.2 ⟨i, hcell⟩) hout
  rw [iteratedStoppingTime_succ']
  change A + hitExitTime V V' (ContinuousPath.shift (A.untopD 0) w) ≤ _
  rw [← ha, ← hT]
  exact h

end SpontaneousStochasticity.Goodexit
