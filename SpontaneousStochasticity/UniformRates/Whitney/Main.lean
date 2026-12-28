module

public import SpontaneousStochasticity.UniformRates.Interfaces.Whitney
import SpontaneousStochasticity.Dirmean.Bump
import SpontaneousStochasticity.UniformRates.Whitney.Split

/-! # The boundary partition for Proposition 2.5 -/

public section

namespace SpontaneousStochasticity.UniformRates

open Whitney MeasureTheory Set

/-- Proposition 2.5, Step 2. Nonnegative smooth tests on cells at the scale
of their boundary distance partition the parent cube. Their scaled sizes
and total volume in each layer satisfy uniform dimensional bounds, and
the partition splits the integral of every integrable density. -/
theorem whitneyPartition : whitneyPartitionStmt := by
  intro d hd
  let : NeZero d := ⟨by omega⟩
  obtain ⟨C, hC, hχ⟩ := Dirmean.exists_dirichlet_cell_bump d
  obtain ⟨L, hL, hder⟩ := layer_derivative d
  let D := max (34 * d * (3 : ℝ) ^ d) (C + d * (C + C * L))
  have hcount : 34 * d * (3 : ℝ) ^ d ≤ D := le_max_left _ _
  have htest : C + d * (C + C * L) ≤ D := le_max_right _ _
  have hCD : C ≤ D := (le_add_of_nonneg_right (by positivity)).trans htest
  refine ⟨D, hC.trans_le hCD, ?_⟩
  intro M Q n z W
  choose χ hb using fun i => hχ (n i)
  choose Z hZ hv using fun i => active_centers (by omega : 1 ≤ d) M (hb i)
  refine ⟨χ, Z, ?_⟩
  intro φ
  refine ⟨fun i => bump_mono (hb i) hCD, hZ, ?_, ?_, ?_, ?_⟩
  · intro i
    exact (hv i).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hcount (by positivity)) ENNReal.toReal_nonneg)
  · intro i k hk
    exact ⟨(active_strip (hb i) ((hZ i k).mp hk)).trans sdiff_subset,
      weight_smooth (hb i) M (z i k), weight_compact (hb i) M (z i k),
      weight_support (hb i) M (z i k), weight_nonneg (hb i) M (z i k),
      (weight_size (hb i) hC hL M (z i k) (hder M (n i))).trans
        (ENNReal.ofReal_le_ofReal htest)⟩
  · intro x hx
    exact (face_series M x hx).congr_fun fun i => sum_weight (hb i) (hZ i) x
  · intro w hw
    exact (integral_layers (M := M) hw).congr_fun fun i => sum_integral_weight (hb i) (hZ i) hw

end SpontaneousStochasticity.UniformRates
