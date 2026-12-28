module

public import SpontaneousStochasticity.CurrentResults.Interfaces.Cells
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

/-! # Counting the unit and smaller cells in all centred cubes -/

public section

namespace SpontaneousStochasticity.CurrentResults.Factors

open Homogenization
open scoped ENNReal

variable {d : ℕ}

/-- A cell is counted once for each enclosing root in the supremum. -/
abbrev Index (d : ℕ) :=
  Σ M : ℕ+, Σ n : ℕ, {Q // Q ∈ cellsAt d M n}

/-- Depth M + n from scale M means signed scale −n. -/
theorem scale_of_mem {M : ℕ+} {n : ℕ} {Q : Homogenization.TriadicCube d}
    (hQ : Q ∈ cellsAt d M n) : Q.scale = -(n : ℤ) := by
  rw [scale_eq_sub_of_mem_descendantsAtDepth hQ]
  change (M.val : ℤ) - ↑(M.val + n) = _
  omega

/-- The weight left in the moment after removing the scale factor of Lemma 10.2. -/
@[expose] noncomputable def weight (b δ p : ℝ) (M : ℕ+) (n : ℕ) : ℝ≥0∞ :=
  ENNReal.ofReal ((3 : ℝ) ^ ((-b * n - δ * M.val) * p))

private noncomputable def geometric (t : ℝ) (n : ℕ) : ℝ≥0∞ :=
  ENNReal.ofReal ((3 : ℝ) ^ (t * n))

private theorem geometric_sum {t : ℝ} (ht : t < 0) :
    (∑' n, geometric t n) < ⊤ := by
  have hr : (3 : ℝ) ^ t < 1 := by
    rw [← Real.rpow_zero (3 : ℝ)]
    exact Real.rpow_lt_rpow_of_exponent_lt (by norm_num) ht
  have hs : Summable (fun n : ℕ => (3 : ℝ) ^ (t * n)) := by
    refine (hasSum_geometric_of_lt_one (Real.rpow_nonneg (by norm_num) _) hr).summable.congr ?_
    intro n
    rw [Real.rpow_mul (by norm_num), Real.rpow_natCast]
  exact lt_top_iff_ne_top.mpr hs.tsum_ofReal_ne_top

private theorem counted_weight (d : ℕ) (b δ p : ℝ) (M : ℕ+) (n : ℕ) :
    (∑' _ : {Q // Q ∈ cellsAt d M n}, weight b δ p M n) =
      geometric (d - δ * p) M.val * geometric (d - b * p) n := by
  rw [tsum_fintype]
  simp only [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_coe]
  simp only [cellsAt, descendantsAtDepth_card, ← pow_mul, Nat.cast_pow, Nat.cast_ofNat]
  unfold weight geometric
  rw [← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_ofNat (n := 3), ← ENNReal.ofReal_pow (by norm_num),
    ← ENNReal.ofReal_mul (by positivity), ← Real.rpow_natCast,
    ← Real.rpow_add (by norm_num), ← Real.rpow_add (by norm_num)]
  congr 2
  push_cast
  ring

/-- The weighted cell count factors into two convergent geometric series. -/
theorem weight_sum {b δ p : ℝ} (hb : (d : ℝ) < b * p) (hδ : (d : ℝ) < δ * p) :
    (∑' x : Index d, weight b δ p x.1 x.2.1) < ⊤ := by
  rw [ENNReal.tsum_sigma']
  simp_rw [ENNReal.tsum_sigma', counted_weight, ENNReal.tsum_mul_left]
  rw [ENNReal.tsum_mul_right]
  refine ENNReal.mul_lt_top ?_ (geometric_sum (sub_neg.mpr hb))
  exact (ENNReal.tsum_comp_le_tsum_of_injective
    (show Function.Injective (fun M : ℕ+ => M.val) from Subtype.val_injective)
    (geometric (d - δ * p))).trans_lt (geometric_sum (sub_neg.mpr hδ))

end SpontaneousStochasticity.CurrentResults.Factors
