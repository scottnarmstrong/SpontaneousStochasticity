module

public import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.LinearAlgebra.Span.Defs

/-!
# Orthogonal projections along increasing subspaces

The projections onto an increasing sequence converge strongly to the projection
onto the closure of its union.
-/

public section

namespace SpontaneousStochasticity.EuclideanProjection

open Filter
open scoped Topology

/-- Strong convergence of orthogonal projections along an increasing exhaustion. -/
theorem tendsto_starProjection_of_monotone {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (V : ℕ → ClosedSubmodule ℝ E) (hV : Monotone V) (x : E) :
    Tendsto (fun n => (V n : Submodule ℝ E).starProjection x) atTop
      (𝓝 ((⨆ n, (V n : Submodule ℝ E)).topologicalClosure.starProjection x)) := by
  let W : Submodule ℝ E := (⨆ n, (V n : Submodule ℝ E)).topologicalClosure
  let y := W.starProjection x
  have hle (n : ℕ) : (V n : Submodule ℝ E) ≤ W :=
    (le_iSup (fun j => (V j : Submodule ℝ E)) n).trans (Submodule.le_topologicalClosure _)
  have hproj (n : ℕ) : (V n : Submodule ℝ E).starProjection x =
      (V n : Submodule ℝ E).starProjection y := by
    have hz : (V n : Submodule ℝ E).starProjection (x - y) = 0 := by
      apply (Submodule.starProjection_apply_eq_zero_iff _).mpr
      exact Submodule.orthogonal_le (hle n) (W.sub_starProjection_mem_orthogonal x)
    exact sub_eq_zero.mp (by simpa only [map_sub] using hz)
  apply Metric.tendsto_atTop.mpr
  intro ε hε
  have hymem : y ∈ W := W.starProjection_apply_mem x
  obtain ⟨z, hz, hyz⟩ := Metric.mem_closure_iff.mp hymem ε hε
  obtain ⟨N, hN⟩ := (Submodule.mem_iSup_of_directed _
    (show Directed (· ≤ ·) (fun n => (V n : Submodule ℝ E)) from hV.directed_le)).mp hz
  refine ⟨N, fun n hn => ?_⟩
  have hzn : z ∈ (V n : Submodule ℝ E) := hV hn hN
  rw [hproj, dist_comm, Submodule.dist_starProjection_eq_infDist]
  exact (Metric.infDist_le_dist_of_mem hzn).trans_lt hyz

end SpontaneousStochasticity.EuclideanProjection
