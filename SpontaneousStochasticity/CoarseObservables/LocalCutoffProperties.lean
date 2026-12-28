module

public import SpontaneousStochasticity.CoarseObservables.LocalCutoff
import Mathlib.Topology.ContinuousMap.Compact

/-! # Dense evaluations and skew symmetry of the local cutoff -/

public section

namespace SpontaneousStochasticity.CoarseObservables

open Filter Homogenization Algsuperdiff.Frozen.Assumptions
open scoped Topology Matrix.Norms.Elementwise

/-- On a compact domain the uniform distance can be computed on any
countable dense sequence. -/
theorem cutoff_dist_eq_iSup_dense {X Y : Type*} [TopologicalSpace X] [CompactSpace X]
    [PseudoMetricSpace Y] {e : ℕ → X} (he : DenseRange e) (f g : C(X, Y)) :
    dist f g = ⨆ n, dist (f (e n)) (g (e n)) := by
  let c := ⨆ n, dist (f (e n)) (g (e n))
  have hb : BddAbove (Set.range fun n => dist (f (e n)) (g (e n))) := by
    refine ⟨dist f g, ?_⟩
    rintro _ ⟨n, rfl⟩
    exact ContinuousMap.dist_apply_le_dist (e n)
  have hc : 0 ≤ c := dist_nonneg.trans (le_ciSup hb 0)
  refine le_antisymm ((ContinuousMap.dist_le hc).2 ?_) ?_
  · intro x
    have hclosed : IsClosed {y : X | dist (f y) (g y) ≤ c} :=
      isClosed_le (f.continuous.dist g.continuous) continuous_const
    exact hclosed.closure_subset_iff.2 (by
      rintro _ ⟨n, rfl⟩
      exact le_ciSup hb n) (he x)
  · exact ciSup_le fun n => ContinuousMap.dist_apply_le_dist (e n)

/-- The cutoff takes skew values, on the convergence and zero branches alike. -/
theorem localCutoff_skew {d : ℕ} (U : Set (Vec d)) [CompactSpace (closure U)]
    (m : ℤ) (j : ShellSequence d) (x : closure U) :
    matTranspose (localCutoff U m j x) = -localCutoff U m j x := by
  by_cases hc : CauchySeq (fun N => localCutoffPartial U m N j)
  · obtain ⟨f, hf⟩ := cauchySeq_tendsto_of_complete hc
    rw [localCutoff_eq_of_tendsto hf]
    ext i k
    change f x k i = -f x i k
    have hlim (i k : Fin d) : Tendsto (fun N => localCutoffPartial U m N j x i k)
        atTop (𝓝 (f x i k)) := by
      have hentry : Continuous (fun A : Mat d => A i k) :=
        (continuous_apply k).comp (continuous_apply i)
      exact ((hentry.comp (continuous_eval_const x)).tendsto f).comp hf
    have he (N : ℕ) : localCutoffPartial U m N j x k i = -localCutoffPartial U m N j x i k := by
      simp only [localCutoffPartial_apply, Matrix.sum_apply, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun n _ => ShellField.skew_entry (j n) x.1 k i
    exact tendsto_nhds_unique (hlim k i) (by simpa only [he] using (hlim i k).neg)
  · rw [localCutoff_eq_zero_of_not_cauchy hc]
    simp only [ContinuousMap.zero_apply, matTranspose, Matrix.transpose_zero, neg_zero]

end SpontaneousStochasticity.CoarseObservables
