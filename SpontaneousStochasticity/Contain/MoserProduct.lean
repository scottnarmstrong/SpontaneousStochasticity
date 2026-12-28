module

public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
public import Mathlib.Analysis.SpecificLimits.Normed

/-!
# The convergent product in Moser iteration

Ported from nitromannitol/subdiffusive-process@4c6b8fa: SubdiffusiveProcess/CoarseGrainingVocab/Section9Support/MoserIterationConstants.lean

The exponent `chi` is any real number greater than one. A coefficient
`8 C (2 chi)^n` in the power inequality produces a uniformly bounded product,
since `sum (n+1) / chi^n` converges. All constants precede the norm sequence.
-/

public section
noncomputable section
open scoped ENNReal NNReal BigOperators
open Filter
namespace SpontaneousStochasticity.Contain

/-- Uniform bound for the full product of constants along geometrically shrinking cubes. -/
theorem containment_exists_moser_product {chi C : ℝ} (hchi : 1 < chi) (_hC : 0 < C) :
    ∃ B S : ℝ, 0 < B ∧ 0 ≤ S ∧
      ∀ K : ℝ, 1 ≤ K → ∀ N : ℕ → ℝ≥0∞,
        (∀ n, N (n + 1) ^ (chi ^ n) ≤
          ENNReal.ofReal (8 * C * (2 * chi) ^ n * K) * N n ^ (chi ^ n)) →
        ∀ n, N n ≤ ENNReal.ofReal (B * K ^ S) * N 0 := by
  have hchi0 : 0 < chi := by linarith
  let D₀ : ℝ := max 1 (max (8 * C) (2 * chi))
  have hD₀1 : 1 ≤ D₀ := le_max_left _ _
  have hCD : 8 * C ≤ D₀ := (le_max_left _ _).trans (le_max_right _ _)
  have hD₀0 : 0 < D₀ := zero_lt_one.trans_le hD₀1
  have hchiD : 2 * chi ≤ D₀ := (le_max_right _ _).trans (le_max_right _ _)
  let b : ℕ → ℝ := fun n => ((n : ℝ) + 1) / chi ^ n
  have hb0 (n : ℕ) : 0 ≤ b n := by dsimp only [b]; positivity
  have hnorm : ‖chi⁻¹‖ < 1 := by
    rw [Real.norm_of_nonneg (inv_nonneg.mpr hchi0.le)]
    exact (inv_lt_one₀ hchi0).mpr hchi
  have hsum : Summable b := by
    have h1 := summable_pow_mul_geometric_of_norm_lt_one (R := ℝ) 1 hnorm
    have h0 := summable_geometric_of_norm_lt_one hnorm
    simpa only [b, pow_one, add_mul, one_mul, div_eq_mul_inv, inv_pow] using h1.add h0
  let S : ℝ := ∑' n, b n
  refine ⟨D₀ ^ S, S, Real.rpow_pos_of_pos hD₀0 _, tsum_nonneg hb0, ?_⟩
  intro K hK N hN n
  let D := D₀ * K
  have hK0 : 0 < K := zero_lt_one.trans_le hK
  have hD1 : 1 ≤ D := one_le_mul_of_one_le_of_one_le hD₀1 hK
  have hD0 : 0 < D := zero_lt_one.trans_le hD1
  have hdle : D₀ ≤ D := by
    exact le_mul_of_one_le_right hD₀0.le hK
  have hcoef (k : ℕ) : 8 * C * (2 * chi) ^ k * K ≤ D ^ (k + 1) := by
    rw [pow_succ']
    calc
      _ = (8 * C * K) * (2 * chi) ^ k := by ring
      _ ≤ D * D ^ k := mul_le_mul (mul_le_mul_of_nonneg_right hCD hK0.le)
        (pow_le_pow_left₀ (by positivity) (hchiD.trans hdle) k) (by positivity) hD0.le
  have hstep (k : ℕ) : N (k + 1) ≤ ENNReal.ofReal (D ^ b k) * N k := by
    have hk0 : 0 < chi ^ k := pow_pos hchi0 k
    have h := (hN k).trans (mul_le_mul' (ENNReal.ofReal_le_ofReal (hcoef k)) le_rfl)
    have hr := ENNReal.rpow_le_rpow h (inv_nonneg.mpr hk0.le)
    rw [ENNReal.mul_rpow_of_nonneg _ _ (inv_nonneg.mpr hk0.le),
      ← ENNReal.rpow_mul, ← ENNReal.rpow_mul, mul_inv_cancel₀ hk0.ne', ENNReal.rpow_one] at hr
    have hDpow : (ENNReal.ofReal (D ^ (k + 1))) ^ (chi ^ k)⁻¹ =
        ENNReal.ofReal (D ^ b k) := by
      rw [ENNReal.ofReal_rpow_of_nonneg (pow_nonneg hD0.le _) (inv_nonneg.mpr hk0.le),
        ← Real.rpow_natCast D (k + 1), ← Real.rpow_mul hD0.le]
      simp only [b, Nat.cast_add, Nat.cast_one, div_eq_mul_inv]
    simpa only [hDpow, ENNReal.rpow_one] using hr
  have hfinite (k : ℕ) : N k ≤ ENNReal.ofReal (D ^ (∑ j ∈ Finset.range k, b j)) * N 0 := by
    induction k with
    | zero => simp
    | succ k ih =>
      refine (hstep k).trans ((mul_le_mul' le_rfl ih).trans_eq ?_)
      rw [Finset.sum_range_succ, Real.rpow_add hD0,
        ENNReal.ofReal_mul (Real.rpow_nonneg hD0.le _)]
      ring
  rw [← Real.mul_rpow hD₀0.le hK0.le]
  refine (hfinite n).trans (mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) le_rfl)
  exact Real.rpow_le_rpow_of_exponent_le hD1 (hsum.sum_le_tsum (Finset.range n) (fun k _ => hb0 k))

end SpontaneousStochasticity.Contain
