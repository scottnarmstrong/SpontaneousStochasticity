module

public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith

/-! # The common disorder threshold for the small-response criterion -/

public section

namespace SpontaneousStochasticity.Composite

/-- After the mean-response constant has been fixed, a single decrease of
the disorder threshold makes the small-response criterion available for
every block width parameter at most one. -/
theorem block_small_response_threshold (C γ₁ : ℝ) (hC : 0 < C) (hγ₁ : 0 < γ₁) :
    ∃ γ₀ : ℝ, 0 < γ₀ ∧ γ₀ ≤ γ₁ ∧ 2 * C * Real.sqrt γ₀ ≤ 1 / 2 ∧
      ∀ γ c₁ J : ℝ, 0 < γ → γ ≤ γ₀ → c₁ ≤ 1 →
        J ≤ C * c₁ * Real.sqrt γ → 2 * J ≤ 1 / 2 := by
  let t := (4 * C)⁻¹
  have ht : 0 < t := inv_pos.mpr (mul_pos (by norm_num) hC)
  let γ₀ := min γ₁ (t ^ 2)
  have hs : Real.sqrt γ₀ ≤ t := by
    rw [← Real.sqrt_sq ht.le]
    exact Real.sqrt_le_sqrt (min_le_right _ _)
  have hCt : 2 * C * t = 1 / 2 := by
    dsimp only [t]
    field_simp [hC.ne']
    ring
  have hgate : 2 * C * Real.sqrt γ₀ ≤ 1 / 2 := by
    rw [← hCt]
    exact mul_le_mul_of_nonneg_left hs (mul_nonneg (by norm_num) hC.le)
  refine ⟨γ₀, lt_min hγ₁ (pow_pos ht 2), min_le_left _ _, hgate, ?_⟩
  intro γ c₁ J _ hγ hc₁ hJ
  calc
    2 * J ≤ 2 * (C * c₁ * Real.sqrt γ) := mul_le_mul_of_nonneg_left hJ (by norm_num)
    _ ≤ 2 * (C * 1 * Real.sqrt γ) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hc₁ hC.le)
          (Real.sqrt_nonneg _)) (by norm_num)
    _ ≤ 2 * C * Real.sqrt γ₀ := by
      rw [mul_one, ← mul_assoc]
      exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hγ)
        (mul_nonneg (by norm_num) hC.le)
    _ ≤ 1 / 2 := hgate

end SpontaneousStochasticity.Composite
