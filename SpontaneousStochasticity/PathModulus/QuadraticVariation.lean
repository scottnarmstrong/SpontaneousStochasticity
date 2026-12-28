module

public import SpontaneousStochasticity.Statements.Defs.PathLaw
public import Algsuperdiff.Section5.Support.VecGauge
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.Linarith

/-! # Squared increments along arbitrary partitions -/

public section

namespace SpontaneousStochasticity.PathModulus

open Filter Homogenization Homogenization.Book.Ch02 MarkovProcess
open scoped NNReal Topology

/-- On a finite horizon, a Hölder bound controls every partition sum by `H² T mesh^(2α - 1)`. The
time list is represented by its first `n + 1` entries. -/
theorem pathModulus_sqIncrements_le_of_holder {d : ℕ} (w : ContinuousPath (Vec d))
    {alpha H : ℝ} (hα : 1 / 2 < alpha) (_hH : 0 ≤ H) (T : ℝ≥0)
    (hHolder : ∀ s t : ℝ≥0, s ≤ t → t ≤ T →
      vecNorm (w t - w s) ≤ H * ((t : ℝ) - (s : ℝ)) ^ alpha)
    (n : ℕ) (u : ℕ → ℝ≥0) (hfirst : u 0 = 0) (hlast : u n = T)
    (hmono : ∀ i < n, u i ≤ u (i + 1)) (mesh : ℝ) (_hmesh : 0 ≤ mesh)
    (hsteps : ∀ i < n, (u (i + 1) : ℝ) - (u i : ℝ) ≤ mesh) :
    ∑ i ∈ Finset.range n, vecNorm (w (u (i + 1)) - w (u i)) ^ 2 ≤
      H ^ 2 * (T : ℝ) * mesh ^ (2 * alpha - 1) := by
  let τ (i : ℕ) := (u (i + 1) : ℝ) - (u i : ℝ)
  have hu : ∀ i ≤ n, u i ≤ T := by
    intro i hi
    rw [← hlast]
    exact Nat.decreasingInduction' (P := fun i => u i ≤ u n)
      (fun j hj _ ih => (hmono j hj).trans ih) hi le_rfl
  have hexp : 0 < 2 * alpha - 1 := by linarith only [hα]
  have hsum : ∑ i ∈ Finset.range n, τ i = (T : ℝ) := by
    calc
      _ = (u n : ℝ) - (u 0 : ℝ) := Finset.sum_range_sub (fun i => (u i : ℝ)) n
      _ = _ := by rw [hfirst, hlast, NNReal.coe_zero, sub_zero]
  have hterm (i : ℕ) (hi : i < n) :
      vecNorm (w (u (i + 1)) - w (u i)) ^ 2 ≤ (H ^ 2 * mesh ^ (2 * alpha - 1)) * τ i := by
    have hu' := hmono i hi
    have hτ : 0 ≤ τ i := sub_nonneg.mpr (NNReal.coe_le_coe.mpr hu')
    have hholder := hHolder (u i) (u (i + 1)) hu' (hu _ (by omega))
    have hnonneg : 0 ≤ vecNorm (w (u (i + 1)) - w (u i)) := norm_nonneg _
    by_cases hτ₀ : τ i = 0
    · have hzero : (u (i + 1) : ℝ) - (u i : ℝ) = 0 := hτ₀
      rw [hzero, Real.zero_rpow (by linarith only [hα] : alpha ≠ 0), mul_zero] at hholder
      rw [le_antisymm hholder hnonneg, hτ₀, mul_zero, zero_pow (by decide : (2 : ℕ) ≠ 0)]
    · calc
        _ ≤ (H * τ i ^ alpha) ^ 2 := pow_le_pow_left₀ hnonneg hholder 2
        _ = (H ^ 2 * τ i ^ (2 * alpha - 1)) * τ i := by
          have hsq : (τ i ^ alpha) ^ 2 = τ i ^ (alpha * 2) := by
            rw [Real.rpow_mul hτ, Real.rpow_two]
          have hsplit : τ i ^ (alpha * 2) = τ i ^ (2 * alpha - 1) * τ i := by
            calc
              _ = τ i ^ ((2 * alpha - 1) + 1) := by congr 1; ring
              _ = _ := by rw [Real.rpow_add (lt_of_le_of_ne hτ (Ne.symm hτ₀)), Real.rpow_one]
          rw [mul_pow, hsq, hsplit, mul_assoc]
        _ ≤ _ := by
          gcongr
          exact hsteps i hi
  calc
    _ ≤ ∑ i ∈ Finset.range n, (H ^ 2 * mesh ^ (2 * alpha - 1)) * τ i :=
      Finset.sum_le_sum fun i hi => hterm i (Finset.mem_range.mp hi)
    _ = _ := by rw [← Finset.mul_sum, hsum]; ring

/-- Squared increments tend to zero along any sequence of partitions with vanishing mesh. -/
theorem pathModulus_tendsto_sqIncrements_of_holder {d : ℕ} (w : ContinuousPath (Vec d))
    {alpha H : ℝ} (hα : 1 / 2 < alpha) (hH : 0 ≤ H) (T : ℝ≥0)
    (hHolder : ∀ s t : ℝ≥0, s ≤ t → t ≤ T →
      vecNorm (w t - w s) ≤ H * ((t : ℝ) - (s : ℝ)) ^ alpha)
    (n : ℕ → ℕ) (u : ℕ → ℕ → ℝ≥0) (hfirst : ∀ j, u j 0 = 0)
    (hlast : ∀ j, u j (n j) = T) (hmono : ∀ j i, i < n j → u j i ≤ u j (i + 1))
    (mesh : ℕ → ℝ) (hmesh : ∀ j, 0 ≤ mesh j)
    (hsteps : ∀ j i, i < n j → (u j (i + 1) : ℝ) - (u j i : ℝ) ≤ mesh j)
    (htend : Tendsto mesh atTop (𝓝 0)) :
    Tendsto (fun j => ∑ i ∈ Finset.range (n j), vecNorm (w (u j (i + 1)) - w (u j i)) ^ 2)
      atTop (𝓝 0) := by
  have hexp : 0 < 2 * alpha - 1 := by linarith only [hα]
  have hpow := (Real.continuousAt_rpow_const 0 (2 * alpha - 1) (.inr hexp.le)).tendsto.comp htend
  rw [Real.zero_rpow hexp.ne'] at hpow
  have hupper := (tendsto_const_nhds (x := H ^ 2 * (T : ℝ))).mul hpow
  rw [mul_zero] at hupper
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hupper
    (fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
    (fun j => pathModulus_sqIncrements_le_of_holder w hα hH T hHolder (n j) (u j)
      (hfirst j) (hlast j) (hmono j) (mesh j) (hmesh j) (hsteps j))

end SpontaneousStochasticity.PathModulus
