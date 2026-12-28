module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Tactic.Ring

/-! # The least drift-dominated scale

The threshold in Section 2 is a geometric profile evaluated at integer scales.
Taking logarithms expresses its first crossing as an integer ceiling.
-/

public section

namespace SpontaneousStochasticity.ABKHomogenization

/-- With inviscid amplitude `D = √(cstar / gamma)`, this is the first
integer scale at which the inviscid profile is at least four times the viscosity. -/
@[expose] noncomputable def activeScale (D gamma nu : {r : ℝ // 0 < r}) : ℤ :=
  ⌈Real.log (4 * nu.1 / D.1) / (gamma.1 * Real.log 3)⌉

/-- The active range consists exactly of the scales above the first crossing. -/
theorem activeScale_le_iff (D gamma nu : {r : ℝ // 0 < r}) (m : ℤ) :
    activeScale D gamma nu ≤ m ↔
      4 * nu.1 ≤ D.1 * (3 : ℝ) ^ (gamma.1 * (m : ℝ)) := by
  have hD := D.2
  have hgamma := gamma.2
  have hnu := nu.2
  have hthree : (0 : ℝ) < 3 := by norm_num
  have hlog : 0 < Real.log 3 := Real.log_pos (by norm_num)
  rw [activeScale, Int.ceil_le, div_le_iff₀ (mul_pos hgamma hlog)]
  rw [mul_comm D.1, ← div_le_iff₀ hD]
  rw [← Real.log_le_log_iff (by positivity) (Real.rpow_pos_of_pos hthree _),
    Real.log_rpow hthree]
  ring_nf

/-- The first crossing is characterized by the strict inequality at its predecessor
and the weak inequality at the crossing itself. -/
theorem activeScale_characterization (D gamma nu : {r : ℝ // 0 < r}) (m : ℤ) :
    m = activeScale D gamma nu ↔
      D.1 * (3 : ℝ) ^ (gamma.1 * ((m - 1 : ℤ) : ℝ)) < 4 * nu.1 ∧
        4 * nu.1 ≤ D.1 * (3 : ℝ) ^ (gamma.1 * (m : ℝ)) := by
  rw [← not_le, ← activeScale_le_iff, ← activeScale_le_iff]
  omega

/-- The threshold inequalities determine a unique integer. -/
theorem existsUnique_activeScale (D gamma nu : {r : ℝ // 0 < r}) :
    ∃! m : ℤ, D.1 * (3 : ℝ) ^ (gamma.1 * ((m - 1 : ℤ) : ℝ)) < 4 * nu.1 ∧
      4 * nu.1 ≤ D.1 * (3 : ℝ) ^ (gamma.1 * (m : ℝ)) := by
  refine ⟨activeScale D gamma nu, (activeScale_characterization D gamma nu _).mp rfl, ?_⟩
  intro m hm
  exact (activeScale_characterization D gamma nu m).mpr hm

end SpontaneousStochasticity.ABKHomogenization
