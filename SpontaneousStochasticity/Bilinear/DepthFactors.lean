module

public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Add

/-! # Exponential depth factors for the boundary and interior estimates -/

public section

namespace SpontaneousStochasticity.Bilinear

open MeasureTheory Set
open scoped ENNReal

/-- Sum a discrete exponential tail to estimate the exact power of the depth factor. -/
theorem bilinear_depth_rpow_moment {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X : Ω → ℕ} (hX : Measurable X) {C β p : ℝ} (hC : 0 < C) (hp : 0 ≤ p)
    (hsmall : p * β * Real.log 3 ≤ C / 2)
    (htail : ∀ k : ℕ, μ {ω | k ≤ X ω} ≤
      ENNReal.ofReal (C * Real.exp (-C * ((k : ℝ) - C)))) :
    (∫⁻ ω, (ENNReal.ofReal ((3 : ℝ) ^ (β * (X ω : ℝ)))) ^ p ∂μ) ≤
      ENNReal.ofReal (C * Real.exp (C ^ 2) / (1 - Real.exp (-C / 2))) := by
  let c (k : ℕ) := ENNReal.ofReal (Real.exp ((p * β * Real.log 3) * (k : ℝ)))
  let A (k : ℕ) := {ω | k ≤ X ω}
  let f (k : ℕ) (ω : Ω) := (A k).indicator (fun _ => c k) ω
  have hA (k : ℕ) : MeasurableSet (A k) := hX (measurableSet_Ici (a := k))
  have hval (ω : Ω) :
      ENNReal.ofReal ((3 : ℝ) ^ (β * (X ω : ℝ))) ^ p = c (X ω) := by
    have hpow : 0 ≤ (3 : ℝ) ^ (β * (X ω : ℝ)) := by positivity
    rw [ENNReal.ofReal_rpow_of_nonneg hpow hp,
      ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3),
      Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 3)]
    dsimp only [c]
    congr 2
    ring
  have hstep (ω : Ω) : ENNReal.ofReal ((3 : ℝ) ^ (β * (X ω : ℝ))) ^ p ≤ ∑' k, f k ω := by
    rw [hval]
    have h : f (X ω) ω = c (X ω) :=
      indicator_of_mem (show ω ∈ A (X ω) from (show X ω ≤ X ω from le_rfl)) (fun _ => c (X ω))
    rw [← h]
    exact ENNReal.le_tsum (f := fun k => f k ω) (X ω)
  have ht₀ : 0 ≤ Real.exp (-C / 2) := Real.exp_nonneg _
  have ht₁ : Real.exp (-C / 2) < 1 := Real.exp_lt_one_iff.2 (by linarith only [hC])
  calc
    _ ≤ ∫⁻ ω, ∑' k, f k ω ∂μ := lintegral_mono hstep
    _ = ∑' k, c k * μ (A k) := by
      rw [lintegral_tsum (fun k => (measurable_const.indicator (hA k)).aemeasurable)]
      exact tsum_congr fun k => lintegral_indicator_const (hA k) (c k)
    _ ≤ ∑' k : ℕ, ENNReal.ofReal (C * Real.exp (C ^ 2) * Real.exp (-C / 2) ^ k) := by
      apply ENNReal.tsum_le_tsum
      intro k
      refine (mul_le_mul_right (htail k) (c k)).trans ?_
      dsimp only [c]
      rw [← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_nat_mul]
      apply ENNReal.ofReal_le_ofReal
      rw [mul_left_comm, ← Real.exp_add, mul_assoc C, ← Real.exp_add]
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hC.le
      have h := mul_le_mul_of_nonneg_right hsmall (Nat.cast_nonneg k)
      linarith only [h, show -C * ((k : ℝ) - C) = -C * k + C ^ 2 by ring]
    _ = _ := by
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity)
        ((summable_geometric_of_lt_one ht₀ ht₁).mul_left _),
        tsum_mul_left, tsum_geometric_of_lt_one ht₀ ht₁]
      rfl

end SpontaneousStochasticity.Bilinear
