module

public import SpontaneousStochasticity.Interfaces.Fixed
import SpontaneousStochasticity.Fixed.FieldAdmission
import SpontaneousStochasticity.Interfaces.Fixed
import SpontaneousStochasticity.Fixed.FieldShellMeasurable
import SpontaneousStochasticity.Grad.StationaryMeanFlux
import SpontaneousStochasticity.Grad.SkewFieldFlux
import SpontaneousStochasticity.Fixed.DefectInterface
import SpontaneousStochasticity.Grad.MeanDefect

/-! # The common fixed-cutoff admission and stationary identities -/

public section

namespace SpontaneousStochasticity.Fixed

open Homogenization MeasureTheory Grad Filter Interfaces.Fixed
open scoped ENNReal Topology

/-- The geometric mean defect envelope forces vanishing mean defect. -/
theorem fixed_mean_defect_vanish {D : ℤ → ℝ} (hD : ∀ n, 0 ≤ D n)
    (r : ℤ) {C α : ℝ} (hC : 0 ≤ C) (hα : 0 < α)
    (hbound : ∀ n : ℤ, r ≤ n → D n ≤ C * (3 : ℝ) ^ (-α * ((n - r : ℤ) : ℝ))) :
    Tendsto D atTop (𝓝 0) := by
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  obtain ⟨N, hN⟩ := fixed_defect_threshold α C (ε / 2) hα (half_pos hε)
  filter_upwards [eventually_ge_atTop (r + (N : ℤ))] with n hn
  have hr : r ≤ n := by omega
  have hn' : (N : ℝ) ≤ ((n - r : ℤ) : ℝ) := by
    exact_mod_cast (show (N : ℤ) ≤ n - r by omega)
  have he := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 3)
    (mul_le_mul_of_nonpos_left hn' (neg_nonpos.mpr hα.le))) hC
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (hD n)]
  exact ((hbound n hr).trans (he.trans (hN N le_rfl))).trans_lt (half_lt_self hε)

end SpontaneousStochasticity.Fixed
