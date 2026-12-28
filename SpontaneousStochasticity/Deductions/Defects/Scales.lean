module

public import SpontaneousStochasticity.Deductions.InterfacesCurrents
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecificLimits.Normed

/-! # Successive viscosity and cell size limits in Lemma 10.9 -/

public section

namespace SpontaneousStochasticity.Deductions.Defects

open CurrentResults Filter Homogenization MeasureTheory TopologicalSpace Yaglom
open scoped Distributions ENNReal Topology

/-- First take the limit with the cell size fixed, then shrink the cells. -/
theorem successive_limits {a C T F X Y b : ℝ} (ha : a < 1)
    {z E : ℕ → ℝ} (hz : Tendsto z atTop (𝓝 b)) (he : Tendsto E atTop (𝓝 0))
    (h : ∀ᶠ n : ℕ in atTop, ∀ i : ℕ,
      let r := (3 : ℝ) ^ (-(n : ℤ))
      |z i| ≤ C * (Real.sqrt T * r ^ (-a / 2) * Real.sqrt (2 * E i) +
        T * r ^ (1 - a) * (2 * F)) * (X + r * Y)) : b = 0 := by
  let r := fun n : ℕ => (3 : ℝ) ^ (-(n : ℤ))
  have hr : Tendsto r atTop (𝓝 0) := by
    simp only [r, zpow_neg, zpow_natCast, ← inv_pow]
    exact tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have ht := hr.rpow_const (Or.inr (show 0 ≤ 1 - a by linarith))
  rw [Real.zero_rpow (by linarith : 1 - a ≠ 0)] at ht
  have hb : ∀ᶠ n in atTop, |b| ≤ C * (T * r n ^ (1 - a) * (2 * F)) * (X + r n * Y) := by
    filter_upwards [h] with n hn
    have hl := (((he.const_mul 2).sqrt.const_mul (Real.sqrt T * r n ^ (-a / 2))).add_const
      (T * r n ^ (1 - a) * (2 * F))).const_mul C
    have hi := le_of_tendsto_of_tendsto hz.abs (hl.mul_const (X + r n * Y)) (Eventually.of_forall hn)
    simpa using hi
  have hi := ge_of_tendsto ((((ht.const_mul T).mul_const (2 * F)).const_mul C).mul
    ((hr.mul_const Y).const_add X)) hb
  exact abs_nonpos_iff.mp (by simpa using hi)

end SpontaneousStochasticity.Deductions.Defects
