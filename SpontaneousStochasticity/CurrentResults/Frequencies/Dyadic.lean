module

public import SpontaneousStochasticity.Statements.Defs.Yaglom.PosReal
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import SpontaneousStochasticity.Current.DyadicIndex
import Mathlib.Analysis.SpecificLimits.Normed

/-! # Absorbing the quadratic dyadic loss at high frequencies -/

public section

namespace SpontaneousStochasticity.CurrentResults.Frequencies

open Filter Current Yaglom
open scoped Topology

private theorem polynomial_geometric_bound {r : ℝ} (hr : 0 ≤ r) (hr' : r < 1) :
    ∃ B : ℝ, ∀ i : ℕ, r ^ i * (1 + (i : ℝ)) ^ 2 ≤ B := by
  have ht : Tendsto (fun i : ℕ => r ^ i * (1 + (i : ℝ)) ^ 2) atTop (𝓝 0) := by
    have h := tendsto_pow_const_mul_const_pow_of_lt_one 2 hr hr'
    have h' := tendsto_self_mul_const_pow_of_lt_one hr hr'
    have h'' := tendsto_pow_atTop_nhds_zero_of_lt_one hr hr'
    have hsum := (h.add (h'.const_mul 2)).add h''
    rw [mul_zero, add_zero, add_zero] at hsum
    refine hsum.congr fun i => ?_
    ring
  obtain ⟨B, hB⟩ := ht.bddAbove_range
  exact ⟨B, fun i => hB (Set.mem_range_self i)⟩

/-- Each viscosity up to and including one lies in a dyadic interval on
which the viscosity power absorbs the loss in the coarse estimate. -/
theorem dyadic_bound {δ C : ℝ} (hδ : 0 < δ) (hC : 0 ≤ C) :
    ∃ D : ℝ, ∀ ν : PosReal, ν.1 ≤ 1 → ∃ i : ℕ,
      (2 : ℝ) ^ (-((i : ℤ) + 1)) ≤ ν.1 ∧ ν.1 ≤ (2 : ℝ) ^ (-(i : ℤ)) ∧
      ν.1 ^ δ * (C * (1 + (i : ℝ)) ^ 2) ≤ D := by
  let r := ((2 : ℝ)⁻¹) ^ δ
  obtain ⟨B, hB⟩ := polynomial_geometric_bound (r := r) (by unfold r; positivity)
    (Real.rpow_lt_one (by norm_num) (by norm_num) hδ)
  refine ⟨C * B, ?_⟩
  intro ν hν
  let i := current_dyadic_index ν.1
  obtain ⟨hlo, hhi, _⟩ := current_dyadic_index_bounds ν.2 hν
  change ((2 : ℝ) ^ i)⁻¹ / 2 ≤ ν.1 at hlo
  change ν.1 ≤ ((2 : ℝ) ^ i)⁻¹ at hhi
  refine ⟨i, ?_, ?_, ?_⟩
  · rw [zpow_neg, zpow_add₀ (by norm_num), zpow_natCast, zpow_one, mul_inv, ← div_eq_mul_inv]
    exact hlo
  · rwa [zpow_neg, zpow_natCast]
  · have hpow : ν.1 ^ δ ≤ r ^ i := by
      unfold r
      rw [← Real.rpow_mul_natCast (by positivity), mul_comm, Real.rpow_natCast_mul (by positivity),
        inv_pow]
      exact Real.rpow_le_rpow ν.2.le hhi hδ.le
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left
      ((mul_le_mul_of_nonneg_right hpow (sq_nonneg _)).trans (hB i)) hC

end SpontaneousStochasticity.CurrentResults.Frequencies
