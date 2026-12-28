module

public import SpontaneousStochasticity.Cellpair.Projection
import Mathlib.Topology.MetricSpace.Thickening

/-! # Fine cells that meet the local test -/

public section

namespace SpontaneousStochasticity.Domain

open Cellpair Filter Function Homogenization MeasureTheory Set
open scoped ENNReal Topology

variable {d : ℕ}

/-- The sides of the descendants of a fixed cube tend to zero. -/
theorem domain_cell_scale_tendsto_zero (Q : Homogenization.TriadicCube d) :
    Tendsto (fun m : ℕ => cubeScaleFactor Q / (3 : ℝ) ^ m) atTop (𝓝 0) := by
  have ht : Tendsto (fun m : ℕ => ((3 : ℝ)⁻¹) ^ m) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  simpa only [inv_pow, div_eq_mul_inv, mul_zero] using ht.const_mul (cubeScaleFactor Q)

/-- For each sufficiently fine depth, the open cells meeting a compact
test lie in the prescribed neighborhood and contain the test up to null
faces. -/
theorem domain_cells_meeting_compact {Q : Homogenization.TriadicCube d} {K V : Set (Vec d)}
    (hK : IsCompact K) (hV : IsOpen V) (hKV : K ⊆ V) (hKQ : K ⊆ openCubeSet Q) :
    ∀ᶠ m : ℕ in atTop, ∃ S : Finset (Homogenization.TriadicCube d),
      S ⊆ descendantsAtDepth Q m ∧
        let N := ⋃ R ∈ S, openCubeSet R
        N ⊆ V ∧ (∀ᵐ x ∂(volume : Measure (Vec d)), x ∈ K → x ∈ N) := by
  classical
  obtain ⟨δ, hδ, hbuffer⟩ := hK.exists_cthickening_subset_open hV hKV
  filter_upwards [(domain_cell_scale_tendsto_zero Q).eventually_lt_const hδ] with m hm
  let S := (descendantsAtDepth Q m).filter fun R => (openCubeSet R ∩ K).Nonempty
  have hS : S ⊆ descendantsAtDepth Q m := Finset.filter_subset _ _
  refine ⟨S, hS, ?_, ?_⟩
  · intro x hx
    obtain ⟨R, hR, hRx⟩ := Set.mem_iUnion₂.mp hx
    obtain ⟨y, hyR, hyK⟩ := (Finset.mem_filter.mp hR).2
    have hxy : dist x y ≤ cubeScaleFactor R := by
      have H := dist_triangle_right x y (cubeCenter R)
      rw [cubeScaleFactor_eq_two_mul_cubeRadius]
      exact H.trans (by
        linarith only [Metric.mem_closedBall.mp (cubeSet_subset_closedBall R (openCubeSet_subset_cubeSet R hRx)),
          Metric.mem_closedBall.mp (cubeSet_subset_closedBall R (openCubeSet_subset_cubeSet R hyR))])
    have hr : cubeScaleFactor R = cubeScaleFactor Q / (3 : ℝ) ^ m := by
      rw [cubeScaleFactor, scale_eq_sub_of_mem_descendantsAtDepth (hS hR), zpow_sub₀ (by norm_num),
        zpow_natCast]
      rfl
    apply hbuffer
    apply Metric.thickening_subset_cthickening
    apply Metric.ball_subset_thickening hyK
    rw [Metric.mem_ball]
    exact (hxy.trans_eq hr).trans_lt hm
  · filter_upwards [ae_eq_openCubeSet_iUnion_cellpair_descendants Q m] with x hx hKx
    obtain ⟨R, hR, hRx⟩ := Set.mem_iUnion₂.mp (hx ▸ hKQ hKx)
    exact Set.mem_iUnion₂.mpr ⟨R, Finset.mem_filter.mpr ⟨hR, ⟨x, hRx, hKx⟩⟩, hRx⟩

end SpontaneousStochasticity.Domain
