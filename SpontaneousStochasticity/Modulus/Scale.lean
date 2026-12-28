module

public import Mathlib.Analysis.SpecialFunctions.Log.Base

/-! # Converting the triadic split scale to radii and logarithms -/

public section

namespace SpontaneousStochasticity.Modulus

private theorem three_pos : (0 : ℝ) < 3 := by norm_num
private theorem one_lt_three : (1 : ℝ) < 3 := by norm_num

/-- The ceiling of the triadic logarithm gives a scale at least `r`, with
its `gamma` power at most `3^gamma * r^gamma`. -/
theorem triadic_ceiling_bounds {r gamma : ℝ} (hr : 0 < r) (hg : 0 ≤ gamma) :
    let N := ⌈Real.logb 3 r⌉
    r ≤ (3 : ℝ) ^ (N : ℝ) ∧ (3 : ℝ) ^ (gamma * (N : ℝ)) ≤ 3 ^ gamma * r ^ gamma := by
  let t := Real.logb 3 r
  change r ≤ (3 : ℝ) ^ (⌈t⌉ : ℝ) ∧
    (3 : ℝ) ^ (gamma * (⌈t⌉ : ℝ)) ≤ 3 ^ gamma * r ^ gamma
  refine ⟨(Real.logb_le_iff_le_rpow one_lt_three hr).1 (Int.le_ceil t), ?_⟩
  have ht : (3 : ℝ) ^ t = r := Real.rpow_logb three_pos (by norm_num) hr
  calc
    _ ≤ (3 : ℝ) ^ (gamma * (t + 1)) :=
      Real.rpow_le_rpow_of_exponent_le one_lt_three.le
        (mul_le_mul_of_nonneg_left (Int.ceil_lt_add_one t).le hg)
    _ = _ := by
      rw [mul_add, mul_one, Real.rpow_add three_pos, mul_comm gamma t,
        Real.rpow_mul three_pos.le, ht, mul_comm]

private theorem log_two_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
private theorem log_three_pos : 0 < Real.log 3 := Real.log_pos one_lt_three

/-- The weight at the split for the modulus is bounded by the two logarithms
in (3.4), with a numerical factor. -/
theorem triadic_ceiling_modulus_weight :
    ∃ L : ℝ, 0 < L ∧ ∀ {R r : ℝ}, 1 ≤ R → 0 < r → r ≤ 1 / 2 →
      Real.sqrt (2 + Real.logb 2 R + (⌈Real.logb 3 r⌉ : ℤ).natAbs) ≤
        L * Real.sqrt (Real.log (2 + R)) * Real.sqrt (Real.log (1 / r)) := by
  let b := Real.log 2
  let c := Real.log 3
  have hb : 0 < b := log_two_pos
  have hc : 0 < c := log_three_pos
  let D := 2 / (b * b) + 1 / (b * b) + 1 / (b * c)
  have hD : 0 < D := by unfold D; positivity
  refine ⟨Real.sqrt D, Real.sqrt_pos.2 hD, ?_⟩
  intro R r hR hr hr₂
  let p := Real.log (2 + R)
  let q := Real.log (1 / r)
  have hp : b ≤ p := Real.log_le_log (by norm_num) (by linarith only [hR])
  have hq : b ≤ q :=
    Real.log_le_log (by norm_num) ((le_div_iff₀ hr).2 (by linarith only [hr₂]))
  have hpq := mul_le_mul hp hq hb.le (hb.le.trans hp)
  have hlogR : Real.log R ≤ p :=
    Real.log_le_log (zero_lt_one.trans_le hR) (by linarith)
  have hlogbR : Real.logb 2 R ≤ p / b :=
    div_le_div_of_nonneg_right hlogR hb.le
  let N := ⌈Real.logb 3 r⌉
  have hN : N ≤ 0 := Int.ceil_le.2 (by
    rw [Int.cast_zero, Real.logb_nonpos_iff one_lt_three hr]
    linarith only [hr₂])
  have hNabs : (N.natAbs : ℝ) = -(N : ℝ) := by
    rw [← Int.cast_natCast, show (N.natAbs : ℤ) = -N from Int.ofNat_natAbs_of_nonpos hN,
      Int.cast_neg]
  have hNlog : (N.natAbs : ℝ) ≤ q / c := by
    rw [hNabs, show q = -Real.log r by
      simp only [q, one_div, Real.log_inv], neg_div]
    exact neg_le_neg (Int.le_ceil (Real.logb 3 r))
  have h2 : (2 : ℝ) ≤ (2 / (b * b)) * (p * q) := by
    calc
      2 = (2 / (b * b)) * (b * b) := by field_simp
      _ ≤ _ := by gcongr
  have hpb : p / b ≤ (1 / (b * b)) * (p * q) := by
    calc
      _ = (1 / (b * b)) * (p * b) := by field_simp
      _ ≤ _ := by
        gcongr
        exact hb.le.trans hp
  have hqc : q / c ≤ (1 / (b * c)) * (p * q) := by
    calc
      _ = (1 / (b * c)) * (b * q) := by field_simp
      _ ≤ _ := by
        gcongr
        exact hb.le.trans hq
  rw [mul_assoc, ← Real.sqrt_mul (hb.le.trans hp), ← Real.sqrt_mul hD.le]
  apply Real.sqrt_le_sqrt
  calc
    _ ≤ 2 + p / b + q / c := add_le_add (add_le_add_right hlogbR _) hNlog
    _ ≤ (2 / (b * b)) * (p * q) + (1 / (b * b)) * (p * q) +
        (1 / (b * c)) * (p * q) := add_le_add (add_le_add h2 hpb) hqc
    _ = _ := by unfold D; ring

/-- The weight at the growth split absorbs into the unused power between
`R^gamma` and `R^(1/2)`. -/
theorem triadic_ceiling_growth_weight {gamma : ℝ} (hg : gamma ≤ 1 / 32) :
    ∃ L : ℝ, 0 < L ∧ ∀ {R : ℝ}, 1 ≤ R →
      Real.sqrt (2 + Real.logb 2 R + (⌈Real.logb 3 R⌉ : ℤ).natAbs) * R ^ gamma ≤
        L * Real.sqrt R := by
  let b := (Real.log 2)⁻¹ + (Real.log 3)⁻¹
  have hb : 0 ≤ b := by unfold b; positivity
  let D := 3 + 2 * b
  have hD : 0 < D := by unfold D; linarith only [hb]
  refine ⟨Real.sqrt D, Real.sqrt_pos.2 hD, ?_⟩
  intro R hR
  have hR₀ : 0 < R := zero_lt_one.trans_le hR
  let N := ⌈Real.logb 3 R⌉
  have hN : 0 ≤ N := Int.ceil_nonneg (Real.logb_nonneg one_lt_three hR)
  have hNabs : (N.natAbs : ℝ) = (N : ℝ) := by
    rw [← Int.cast_natCast, show (N.natAbs : ℤ) = N from Int.natAbs_of_nonneg hN]
  have hlog : Real.log R ≤ 2 * R ^ (1 / 2 : ℝ) := by
    have h := Real.log_le_rpow_div hR₀.le (by norm_num : (0 : ℝ) < 1 / 2)
    linarith only [h]
  have hpow : 1 ≤ R ^ (1 / 2 : ℝ) := Real.one_le_rpow hR (by norm_num)
  have hweight : 2 + Real.logb 2 R + (N.natAbs : ℝ) ≤ D * R ^ (1 / 2 : ℝ) := by
    rw [hNabs]
    calc
      _ ≤ 2 + Real.logb 2 R + (Real.logb 3 R + 1) := by
        exact add_le_add_right (Int.ceil_lt_add_one _).le _
      _ = 3 + b * Real.log R := by unfold b Real.logb; simp only [div_eq_mul_inv]; ring
      _ ≤ 3 * R ^ (1 / 2 : ℝ) + b * (2 * R ^ (1 / 2 : ℝ)) :=
        add_le_add (le_mul_of_one_le_right (by norm_num) hpow)
          (mul_le_mul_of_nonneg_left hlog hb)
      _ = _ := by unfold D; ring
  calc
    _ ≤ Real.sqrt (D * R ^ (1 / 2 : ℝ)) * R ^ (1 / 4 : ℝ) := by
      exact mul_le_mul (Real.sqrt_le_sqrt hweight)
        (Real.rpow_le_rpow_of_exponent_le hR (by linarith only [hg]))
        (Real.rpow_nonneg hR₀.le _) (Real.sqrt_nonneg _)
    _ = _ := by
      rw [Real.sqrt_mul hD.le, mul_assoc, Real.sqrt_eq_rpow (R ^ (1 / 2 : ℝ)),
        ← Real.rpow_mul hR₀.le, show (1 / 2 : ℝ) * (1 / 2) = 1 / 4 by norm_num,
        ← Real.rpow_add hR₀, show (1 / 4 : ℝ) + 1 / 4 = 1 / 2 by norm_num,
        ← Real.sqrt_eq_rpow]

end SpontaneousStochasticity.Modulus
