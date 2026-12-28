module

public import SpontaneousStochasticity.CoarseObservables.Multiscale
import Homogenization.Deterministic.MultiscaleQuantitiesBasic.Foundation.Geometric
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Topology.Order.Lattice

/-! # Uniform depth tails for series and suprema -/

public section

namespace SpontaneousStochasticity.CoarseObservables

open Filter
open Homogenization.Book.Ch02 (geometricWeight)
open scoped Topology

variable {X : Type*} [TopologicalSpace X]

/-- Summing geometrically weighted, uniformly bounded continuous functions
preserves continuity on the coefficient set. -/
theorem continuousOn_coarse_weighted_sum {S : Set X} {H : ℕ → X → ℝ} {s q C : ℝ}
    (hsq : 0 < s * q) (hcont : ∀ n, ContinuousOn (H n) S)
    (hbound : ∀ n x, x ∈ S → 0 ≤ H n x ∧ H n x ≤ C) :
    ContinuousOn (fun x => ∑' n : ℕ, geometricWeight s q n * H n x) S := by
  apply continuousOn_tsum (fun n => continuousOn_const.mul (hcont n))
    ((Homogenization.summable_geometricWeight hsq).mul_right C)
  intro n x hx
  have hw : 0 ≤ geometricWeight s q n := Homogenization.geometricWeight_nonneg n hsq.le
  have hh := hbound n x hx
  change ‖geometricWeight s q n * H n x‖ ≤ _
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hw hh.1)]
  exact mul_le_mul_of_nonneg_left hh.2 hw

omit [TopologicalSpace X] in
private theorem coarse_weightedSup_uniform {S : Set X} {H : ℕ → X → ℝ} {w : ℕ → ℝ}
    {C : ℝ} (hC : 0 ≤ C) (hw : ∀ n, 0 ≤ w n ∧ w n ≤ 1) (hwlim : Tendsto w atTop (𝓝 0))
    (hbound : ∀ n x, x ∈ S → 0 ≤ H n x ∧ H n x ≤ C) :
    TendstoUniformlyOn
      (fun N x => (Finset.range (N + 1)).sup' Finset.nonempty_range_add_one (fun n => w n * H n x))
      (fun x => ⨆ n, w n * H n x) atTop S := by
  refine Metric.tendstoUniformlyOn_iff.2 fun ε hε => ?_
  have hlim : Tendsto (fun n => w n * C) atTop (𝓝 0) := by
    simpa only [zero_mul] using hwlim.mul_const C
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 (hlim.eventually (gt_mem_nhds (half_pos hε)))
  filter_upwards [eventually_ge_atTop N₀] with N hN x hx
  let G := fun n => w n * H n x
  let a := (Finset.range (N + 1)).sup' Finset.nonempty_range_add_one G
  have ha0 : 0 ≤ a := (mul_nonneg (hw 0).1 (hbound 0 x hx).1).trans
    (Finset.le_sup' G (Finset.mem_range.2 (Nat.zero_lt_succ N)))
  have hbdd : BddAbove (Set.range G) := by
    refine ⟨C, ?_⟩
    rintro _ ⟨n, rfl⟩
    exact (mul_le_mul_of_nonneg_left (hbound n x hx).2 (hw n).1).trans
      ((mul_le_mul_of_nonneg_right (hw n).2 hC).trans_eq (one_mul C))
  have hale : a ≤ ⨆ n, G n := by
    apply Finset.sup'_le
    intro n _
    exact le_ciSup hbdd n
  have hsup : (⨆ n, G n) ≤ a + ε / 2 := by
    apply ciSup_le
    intro n
    by_cases hn : n < N + 1
    · exact (Finset.le_sup' G (Finset.mem_range.2 hn)).trans (by linarith)
    · have hlt : w n * C < ε / 2 := hN₀ n (hN.trans (by omega))
      have hlt' := (mul_le_mul_of_nonneg_left (hbound n x hx).2 (hw n).1).trans_lt hlt
      change w n * H n x ≤ _
      linarith
  change dist (⨆ n, G n) a < ε
  rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hale)]
  linarith

/-- The infinite-depth weighted supremum is continuous once the discarded
tail tends to zero uniformly in the coefficient. -/
theorem continuousOn_coarse_weighted_sup {S : Set X} {H : ℕ → X → ℝ} {w : ℕ → ℝ}
    {C : ℝ} (hC : 0 ≤ C) (hw : ∀ n, 0 ≤ w n ∧ w n ≤ 1) (hwlim : Tendsto w atTop (𝓝 0))
    (hcont : ∀ n, ContinuousOn (H n) S)
    (hbound : ∀ n x, x ∈ S → 0 ≤ H n x ∧ H n x ≤ C) :
    ContinuousOn (fun x => ⨆ n, w n * H n x) S :=
  (coarse_weightedSup_uniform hC hw hwlim hbound).continuousOn
    (Frequently.of_forall fun _ =>
      ContinuousOn.finset_sup'_apply Finset.nonempty_range_add_one fun n _ =>
        continuousOn_const.mul (hcont n))

end SpontaneousStochasticity.CoarseObservables
