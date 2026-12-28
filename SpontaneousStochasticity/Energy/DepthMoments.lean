module

public import SpontaneousStochasticity.CutoffRegularity.LocalDepth
public import SpontaneousStochasticity.CutoffRegularity.LiteralDepth
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import SpontaneousStochasticity.Shell.Restrictions

/-! # Exponential moments of the local top-cube depth -/

public section

namespace SpontaneousStochasticity.Energy

open Algsuperdiff.Frozen.Assumptions Homogenization MeasureTheory
open scoped ENNReal

private theorem energy_exponential_moment_of_tail {C rate D : ℝ}
    (hC : 0 ≤ C) (hDrate : D < rate) :
    ∃ B : ℝ, 0 < B ∧ ∀ {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
      [IsProbabilityMeasure μ] (N : Ω → ℕ∞), Measurable N →
      (∀ k : ℕ, μ {ω | (k : ℕ∞) ≤ N ω} ≤ ENNReal.ofReal (C * Real.exp (-rate * (k : ℝ)))) →
      (∫⁻ ω, ENNReal.ofReal (Real.exp (D * ((N ω).toNat : ℝ))) ∂μ) ≤ ENNReal.ofReal B := by
  let a (n : ℕ) := Real.exp ((D - rate) * (n : ℝ))
  have ha (n : ℕ) : 0 ≤ a n := Real.exp_nonneg _
  have hs : Summable a := by
    have hlt : Real.exp (D - rate) < 1 := Real.exp_lt_one_iff.mpr (sub_neg.2 hDrate)
    simpa only [a, ← Real.exp_nat_mul, mul_comm] using
      summable_geometric_of_lt_one (Real.exp_nonneg _) hlt
  let K := C * Real.exp D
  have hK : 0 ≤ K := mul_nonneg hC (Real.exp_nonneg _)
  let B := 1 + ∑' n : ℕ, K * a n
  have hsum : 0 ≤ ∑' n : ℕ, K * a n := tsum_nonneg fun n => mul_nonneg hK (ha n)
  refine ⟨B, add_pos_of_pos_of_nonneg zero_lt_one hsum, ?_⟩
  intro Ω _ μ _ N hN htail
  let S (n : ℕ) := {ω | (n : ℕ∞) ≤ N ω}
  let f (n : ℕ) : Ω → ℝ≥0∞ :=
    (S n).indicator (fun _ => ENNReal.ofReal (Real.exp (D * ((n : ℝ) + 1))))
  have hS (n : ℕ) : MeasurableSet (S n) := hN (Set.to_countable (Set.Ici (n : ℕ∞))).measurableSet
  have hf (n : ℕ) : Measurable (f n) := measurable_const.indicator (hS n)
  have he (ω : Ω) : ENNReal.ofReal (Real.exp (D * ((N ω).toNat : ℝ))) ≤ 1 + ∑' n, f n ω := by
    cases h : (N ω).toNat with
    | zero =>
      rw [Nat.cast_zero, mul_zero, Real.exp_zero, ENNReal.ofReal_one]
      exact le_add_of_nonneg_right zero_le
    | succ n =>
      have hn : (n : ℕ∞) ≤ N ω :=
        (Nat.cast_le.mpr (show n ≤ (N ω).toNat by omega)).trans (ENat.natCast_toNat_le_self _)
      calc
        _ = f n ω := by
          rw [Nat.cast_succ]
          unfold f
          rw [Set.indicator_of_mem (show ω ∈ S n from hn)]
        _ ≤ ∑' j, f j ω := ENNReal.le_tsum (f := fun j => f j ω) n
        _ ≤ _ := le_add_of_nonneg_left zero_le
  calc
    _ ≤ ∫⁻ ω, (1 + ∑' n, f n ω) ∂μ := lintegral_mono he
    _ = 1 + ∑' n : ℕ, ENNReal.ofReal (Real.exp (D * ((n : ℝ) + 1))) * μ (S n) := by
      rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
        lintegral_tsum (fun n => (hf n).aemeasurable)]
      congr 1
      apply tsum_congr
      intro n
      simp only [f, lintegral_indicator (hS n), lintegral_const, Measure.restrict_apply_univ]
    _ ≤ ENNReal.ofReal B := by
      dsimp only [B]
      rw [ENNReal.ofReal_add zero_le_one hsum, ENNReal.ofReal_one,
        ENNReal.ofReal_tsum_of_nonneg (fun n => mul_nonneg hK (ha n)) (hs.mul_left K)]
      apply add_le_add_right
      apply ENNReal.tsum_le_tsum
      intro n
      refine (mul_le_mul_right (htail n) _).trans_eq ?_
      rw [← ENNReal.ofReal_mul (Real.exp_nonneg _)]
      dsimp only [K, a]
      rw [← mul_assoc, mul_comm (Real.exp _) C, mul_assoc, ← Real.exp_add, mul_assoc,
        ← Real.exp_add]
      congr 2
      ring_nf

end SpontaneousStochasticity.Energy
