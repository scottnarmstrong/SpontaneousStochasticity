module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Homogenization.Book.Ch05.Theorems.Section52.GeometrySeries.DescendantCardinality

/-! # Summing the boundary layers in Proposition 2.5 -/

public section

namespace SpontaneousStochasticity.UniformRates.Summation

open scoped ENNReal

/-- At scale M − 2 − i, the strip volume times the two Hölder losses
decays geometrically in i. -/
theorem layer_weight (M : ℤ) (β : ℝ) (i : ℕ) :
    let n := M - 2 - (i : ℤ)
    (3 : ℝ) ^ (n - M) * (3 : ℝ) ^ (-2 * β * (n : ℝ)) =
      (3 : ℝ) ^ ((1 - 2 * β) * ((M : ℝ) - 2) - (M : ℝ)) *
        (3 : ℝ) ^ (-(1 - 2 * β) * (i : ℝ)) := by
  intro n
  rw [← Real.rpow_intCast, ← Real.rpow_add (by norm_num : (0 : ℝ) < 3),
    ← Real.rpow_add (by norm_num : (0 : ℝ) < 3)]
  congr 1
  unfold n
  push_cast
  ring

/-- The layer count absorbs both Hölder losses for β ≤ 1/4. The resulting
constant is independent of the common factor t in the cell bounds. -/
theorem layer_sum_bound {β D V B : ℝ} (hβ : β ≤ 1 / 4) (hD : 0 < D)
    (hV : 0 < V) (hB : 0 < B) (M : ℤ) (N v : ℕ → ℝ)
    (hcount : ∀ i : ℕ, N i * v i ≤ D * (3 : ℝ) ^ (M - 2 - (i : ℤ) - M) * V) :
    ∃ K : ℝ, 0 < K ∧ ∀ t : ℝ, 0 ≤ t →
      (∑' i : ℕ, ENNReal.ofReal (N i *
        (B * v i * (3 : ℝ) ^ (-2 * β * ((M - 2 - (i : ℤ) : ℤ) : ℝ)) * t))) ≤
          ENNReal.ofReal (K * t) := by
  let W := (3 : ℝ) ^ ((1 - 2 * β) * ((M : ℝ) - 2) - (M : ℝ))
  let a (i : ℕ) := (3 : ℝ) ^ (-(1 - 2 * β) * (i : ℝ))
  let L := B * D * V * W
  have hL : 0 < L := by unfold L W; positivity
  have ha (i : ℕ) : 0 < a i := by unfold a; positivity
  have hsum : Summable a :=
    Homogenization.Book.Ch05.Section52.summable_rpow_three_neg_mul_nat
      (gap := 1 - 2 * β) (by linarith only [hβ])
  have hpos := hsum.tsum_pos (fun i => (ha i).le) 0 (ha 0)
  refine ⟨L * ∑' i, a i, mul_pos hL hpos, ?_⟩
  intro t ht
  calc
    _ ≤ ∑' i, ENNReal.ofReal (L * a i * t) := by
      apply ENNReal.tsum_le_tsum
      intro i
      apply ENNReal.ofReal_le_ofReal
      let n := M - 2 - (i : ℤ)
      let w := (3 : ℝ) ^ (-2 * β * (n : ℝ))
      have hw : 0 < w := by unfold w; positivity
      have he : (3 : ℝ) ^ (n - M) * w = W * a i := layer_weight M β i
      calc
        _ = B * (N i * v i) * w * t := by change N i * (B * v i * w * t) = _; ring
        _ ≤ B * (D * (3 : ℝ) ^ (n - M) * V) * w * t :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (hcount i) hB.le) hw.le) ht
        _ = B * D * V * ((3 : ℝ) ^ (n - M) * w) * t := by ring
        _ = L * a i * t := by rw [he]; unfold L; ring
    _ = _ := by
      rw [← ENNReal.ofReal_tsum_of_nonneg
        (fun i => mul_nonneg (mul_pos hL (ha i)).le ht) ((hsum.mul_left L).mul_right t),
        tsum_mul_right, tsum_mul_left]

end SpontaneousStochasticity.UniformRates.Summation
