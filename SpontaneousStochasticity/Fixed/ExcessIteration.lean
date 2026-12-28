module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.Order.LiminfLimsup

/-!
# Parameters and the excess iteration from infinity

The sequences in the iteration are indexed by increasing scale on one
arithmetic progression. Each inequality controls the smaller scale from the
next larger scale.
-/

public section

namespace SpontaneousStochasticity.Fixed

open Filter Set
open scoped Topology

/-- Choose the scale step using the affine excess constant. -/
theorem exists_fixed_excess_step (C : ℝ) :
    ∃ b : ℕ, 3 ≤ b ∧ C * (3 : ℝ) ^ (-(b : ℤ)) ≤ 1 / 4 := by
  have hpow : Tendsto (fun n : ℕ => (3 : ℝ) ^ (-(n : ℤ))) atTop (𝓝 0) := by
    have h := tendsto_pow_atTop_nhds_zero_of_lt_one
      (show 0 ≤ (3 : ℝ)⁻¹ by norm_num) (show (3 : ℝ)⁻¹ < 1 by norm_num)
    simpa only [inv_pow, zpow_neg, zpow_natCast] using h
  have h := (tendsto_const_nhds (x := C)).mul hpow
  rw [mul_zero] at h
  have hsmall := h.eventually_le_const (show (0 : ℝ) < 1 / 4 by norm_num)
  exact ((eventually_ge_atTop 3).and hsmall).exists

/-- Both absorption thresholds for the defect accuracy, after the step and
the slope comparison constant have been fixed. -/
theorem exists_fixed_excess_accuracy {d b : ℕ} {C K' α : ℝ}
    (hC : 0 < C) (hK' : 0 < K') (hα : 0 < α) :
    let K := C * (3 : ℝ) ^ ((1 + (d : ℝ) / 2) * (b : ℝ))
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ K * δ ≤ 1 / 4 ∧
      4 * K' * K * δ / (1 - (3 : ℝ) ^ (-α)) ≤ 1 / 2 := by
  intro K
  have hK : 0 < K := mul_pos hC (Real.rpow_pos_of_pos (by norm_num) _)
  have hgap : 0 < 1 - (3 : ℝ) ^ (-α) := sub_pos.mpr
    (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (neg_lt_zero.mpr hα))
  let δ := min 1 (min (1 / (4 * K)) ((1 - (3 : ℝ) ^ (-α)) / (8 * K' * K)))
  have hδa : δ ≤ 1 / (4 * K) := (min_le_right _ _).trans (min_le_left _ _)
  have hδb : δ ≤ (1 - (3 : ℝ) ^ (-α)) / (8 * K' * K) :=
    (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨δ, lt_min zero_lt_one (lt_min (by positivity) (by positivity)), min_le_left _ _, ?_, ?_⟩
  · have h := (le_div_iff₀ (show 0 < 4 * K by positivity)).mp hδa
    linarith only [show δ * (4 * K) = 4 * (K * δ) by ring, h]
  · have h := (le_div_iff₀ (show 0 < 8 * K' * K by positivity)).mp hδb
    apply (div_le_iff₀ hgap).mpr
    linarith only [show δ * (8 * K' * K) = 2 * (4 * K' * K * δ) by ring, h]

private theorem fixed_excess_of_bounded_slope {E σ : ℕ → ℝ} {a ρ B : ℝ}
    (ha : 0 ≤ a) (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ < 1) (hB : 0 ≤ B)
    (hσ : ∀ n, σ n ≤ B) (hE : Tendsto E atTop (𝓝 0))
    (hstep : ∀ n, E n ≤ E (n + 1) / 2 + a * ρ ^ n * σ (n + 1)) :
    ∀ n, E n ≤ 2 * a * B * ρ ^ n := by
  let v (n : ℕ) := E n - 2 * a * B * ρ ^ n
  have hv : Tendsto v atTop (𝓝 0) := by
    have hp := tendsto_pow_atTop_nhds_zero_of_lt_one hρ₀ hρ₁
    simpa only [v, mul_zero, sub_zero] using hE.sub (tendsto_const_nhds.mul hp)
  have hvstep (n : ℕ) : v n ≤ v (n + 1) / 2 := by
    have hforcing := mul_le_mul_of_nonneg_left (hσ (n + 1))
      (mul_nonneg ha (pow_nonneg hρ₀ n))
    have hpow := mul_le_mul_of_nonneg_left hρ₁.le
      (mul_nonneg (mul_nonneg ha hB) (pow_nonneg hρ₀ n))
    dsimp only [v]
    rw [pow_succ]
    linarith only [hstep n, hforcing,
      show a * ρ ^ n * B = a * B * ρ ^ n by ring,
      show 2 * a * B * (ρ ^ n * ρ) = 2 * (a * B * ρ ^ n * ρ) by ring,
      mul_one (a * B * ρ ^ n), hpow]
  have hmono : Monotone (fun n => max (v n) 0) := monotone_nat_of_le_succ fun n => by
    apply max_le (hvstep n |>.trans ?_) (le_max_right _ _)
    rcases le_total (v (n + 1)) 0 with hn | hn
    · exact (div_nonpos_of_nonpos_of_nonneg hn (by norm_num)).trans (le_max_right _ _)
    · exact (half_le_self hn).trans (le_max_left _ _)
  intro n
  have hlim : Tendsto (fun n => max (v n) 0) atTop (𝓝 0) := by
    simpa only [max_self] using hv.max (tendsto_const_nhds (x := (0 : ℝ)))
  have h := hmono.ge_of_tendsto hlim n
  have h' := (le_max_left (v n) 0).trans h
  exact sub_nonpos.mp h'

/-- The two inequalities from the excess and affine-slope comparison give a
uniform slope bound and geometric excess decay. Here `ρ` is the decay factor
between consecutive scales on the progression. -/
theorem fixed_excess_iteration_from_infinity {E σ : ℕ → ℝ} {a ρ K' : ℝ}
    (ha : 0 ≤ a) (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ < 1) (hK' : 0 ≤ K')
    (habsorb : 4 * K' * a / (1 - ρ) ≤ 1 / 2)
    (hE : Tendsto E atTop (𝓝 0)) (hσ : Tendsto σ atTop (𝓝 1))
    (hstep : ∀ n, E n ≤ E (n + 1) / 2 + a * ρ ^ n * σ (n + 1))
    (hslope : ∀ n, σ n ≤ σ (n + 1) + K' * (E n + E (n + 1))) :
    ∀ n, σ n ≤ 2 ∧ E n ≤ 4 * a * ρ ^ n := by
  let B := sSup (range σ)
  have hB := hσ.bddAbove_range
  have hσB (n : ℕ) : σ n ≤ B := le_csSup hB (mem_range_self n)
  have hB₀ : 0 ≤ B := zero_le_one.trans (le_of_tendsto' hσ hσB)
  have he := fixed_excess_of_bounded_slope ha hρ₀ hρ₁ hB₀ hσB hE hstep
  let D := 4 * K' * a * B / (1 - ρ)
  have hD₀ : 0 ≤ D := div_nonneg (by positivity) (sub_pos.mpr hρ₁).le
  have hD (n : ℕ) : D * ρ ^ n = D * ρ ^ (n + 1) + 4 * K' * a * B * ρ ^ n := by
    have hh : D * (1 - ρ) = 4 * K' * a * B := div_mul_cancel₀ _ (sub_pos.mpr hρ₁).ne'
    rw [pow_succ, ← hh]
    ring
  have hmono : Monotone (fun n => σ n - D * ρ ^ n) := monotone_nat_of_le_succ fun n => by
    have hpower : ρ ^ (n + 1) ≤ ρ ^ n := by
      rw [pow_succ]
      exact mul_le_of_le_one_right (pow_nonneg hρ₀ n) hρ₁.le
    have hstep' := mul_le_mul_of_nonneg_left
      (add_le_add (he n) ((he (n + 1)).trans
        (mul_le_mul_of_nonneg_left hpower (by positivity)))) hK'
    linarith only [hslope n, hstep', hD n,
      show K' * (2 * a * B * ρ ^ n + 2 * a * B * ρ ^ n) = 4 * K' * a * B * ρ ^ n by ring]
  have ht : Tendsto (fun n => σ n - D * ρ ^ n) atTop (𝓝 1) := by
    simpa only [mul_zero, sub_zero] using hσ.sub
      (tendsto_const_nhds.mul (tendsto_pow_atTop_nhds_zero_of_lt_one hρ₀ hρ₁))
  have hDle : D ≤ B / 2 := by
    dsimp only [D]
    calc
      _ = (4 * K' * a / (1 - ρ)) * B := by ring
      _ ≤ _ := (mul_le_mul_of_nonneg_right habsorb hB₀).trans_eq (by ring)
  have hB₂ : B ≤ 2 := by
    have h : B ≤ 1 + D := csSup_le (range_nonempty σ) fun x ⟨n, hn⟩ => by
      have hh := hmono.ge_of_tendsto ht n
      rw [← hn]
      have hp : D * ρ ^ n ≤ D := mul_le_of_le_one_right hD₀ (pow_le_one₀ hρ₀ hρ₁.le)
      linarith only [hh, hp]
    linarith only [h, hDle]
  intro n
  exact ⟨(hσB n).trans hB₂, (he n).trans (by
    convert mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hB₂
      (show 0 ≤ 2 * a by positivity)) (pow_nonneg hρ₀ n) using 1
    ring)⟩

end SpontaneousStochasticity.Fixed
