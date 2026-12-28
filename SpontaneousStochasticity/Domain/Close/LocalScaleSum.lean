module

public import Mathlib.Topology.Algebra.InfiniteSum.Real
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecificLimits.Normed

/-! # The geometric series in the local pairing estimate -/

public section

namespace SpontaneousStochasticity.Domain

open Filter
open scoped Topology

/-- The two geometric exponents in Step 6 factor into the coarsest-scale
gradient bound times the scale of the test increments. -/
theorem domain_local_scale_sum {a : ℝ} (ha : 0 < a) (ha' : a ≤ 1 / 2) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (r E F T D : ℝ), 0 < r → 0 ≤ E → 0 ≤ F → 0 ≤ T → 0 ≤ D →
      ∀ (B : ℝ) (I : ℕ → ℝ) (p : ℝ), Tendsto (fun N => B + ∑ n ∈ Finset.range N, I n) atTop (𝓝 p) →
        |B| ≤ (E * r ^ (-a / 2) + F * r ^ (1 - a)) * (T + r * D) →
        (∀ n, |I n| ≤
          (E * (r / (3 : ℝ) ^ (n + 1)) ^ (-a / 2) +
            F * (r / (3 : ℝ) ^ (n + 1)) ^ (1 - a)) * (2 * (r / (3 : ℝ) ^ n) * D)) →
        |p| ≤ C * (E * r ^ (-a / 2) + F * r ^ (1 - a)) * (T + r * D) := by
  let b₁ := 1 - a / 2
  let b₂ := 2 - a
  let c := (3 : ℝ) ^ (a / 2)
  let L (b : ℝ) := (1 - ((3 : ℝ) ^ b)⁻¹)⁻¹
  have hb₁ : 0 < b₁ := by dsimp only [b₁]; linarith
  have hb₂ : 0 < b₂ := by dsimp only [b₂]; linarith
  have hL (b : ℝ) (hb : 0 < b) : 0 ≤ L b :=
    inv_nonneg.mpr (sub_nonneg.mpr (inv_le_one_of_one_le₀
      (Real.one_lt_rpow (by norm_num) hb).le))
  let C := 1 + 2 * c * max (L b₁) (L b₂)
  have hc : 0 ≤ c := by dsimp only [c]; positivity
  have hmax : 0 ≤ max (L b₁) (L b₂) := (hL _ hb₁).trans (le_max_left ..)
  refine ⟨C, le_add_of_nonneg_right (by positivity), ?_⟩
  intro r E F T D hr hE hF hT hD B I p hp hB hI
  let rₙ (n : ℕ) := r / (3 : ℝ) ^ n
  let S (n : ℕ) := (E * (rₙ n) ^ b₁ + F * (rₙ n) ^ b₂) * (2 * c * D)
  have hS (n : ℕ) : |I n| ≤ S n := by
    have hrn : 0 < rₙ n := by dsimp only [rₙ]; positivity
    have hs : rₙ (n + 1) = rₙ n / 3 := by dsimp only [rₙ]; rw [pow_succ, div_div]
    have hpow (b : ℝ) : (rₙ n / 3) ^ b = (rₙ n) ^ b * (3 : ℝ) ^ (-b) := by
      rw [Real.div_rpow hrn.le (by norm_num), div_eq_mul_inv, Real.rpow_neg (by norm_num)]
    have hc' : (3 : ℝ) ^ (-(1 - a)) ≤ c :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    refine (hI n).trans ?_
    change (E * (rₙ (n + 1)) ^ (-a / 2) + F * (rₙ (n + 1)) ^ (1 - a)) *
      (2 * rₙ n * D) ≤ _
    rw [hs, hpow, hpow, show -(-a / 2) = a / 2 by ring]
    refine (mul_le_mul_of_nonneg_right
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hc' (Real.rpow_nonneg hrn.le _)) hF))
      (by positivity)).trans_eq ?_
    dsimp only [S]
    rw [show (rₙ n) ^ b₁ = (rₙ n) ^ (-a / 2) * rₙ n by
      conv_rhs => rhs; rw [← Real.rpow_one (rₙ n)]
      rw [← Real.rpow_add hrn]; congr 1; dsimp only [b₁]; ring,
      show (rₙ n) ^ b₂ = (rₙ n) ^ (1 - a) * rₙ n by
        conv_rhs => rhs; rw [← Real.rpow_one (rₙ n)]
        rw [← Real.rpow_add hrn]; congr 1; dsimp only [b₂]; ring]
    ring
  have hseries (b : ℝ) (hb : 0 < b) : HasSum (fun n => (rₙ n) ^ b) (r ^ b * L b) := by
    have ht := (hasSum_geometric_of_lt_one
      (inv_nonneg.mpr (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 3) b))
      (inv_lt_one_of_one_lt₀ (Real.one_lt_rpow (by norm_num : (1 : ℝ) < 3) hb))).mul_left (r ^ b)
    convert ht using 1
    funext n
    dsimp only [rₙ]
    rw [Real.div_rpow hr.le (by positivity), ← Real.rpow_natCast,
      ← Real.rpow_mul (by norm_num), mul_comm (n : ℝ), Real.rpow_mul (by norm_num),
      Real.rpow_natCast, inv_pow, div_eq_mul_inv]
  have hsum : HasSum S ((E * (r ^ b₁ * L b₁) + F * (r ^ b₂ * L b₂)) * (2 * c * D)) :=
    (((hseries _ hb₁).mul_left E).add ((hseries _ hb₂).mul_left F)).mul_right (2 * c * D)
  let T₀ := (E * r ^ (-a / 2) + F * r ^ (1 - a)) * (T + r * D)
  have habs : Tendsto (fun N => |B + ∑ n ∈ Finset.range N, I n|) atTop (𝓝 |p|) := hp.abs
  have hbound := le_of_tendsto_of_tendsto habs (hsum.tendsto_sum_nat.const_add T₀)
    (Eventually.of_forall fun N => (abs_add_le ..).trans
      (add_le_add hB ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun n _ => hS n))))
  have he₁ : r ^ b₁ = r ^ (-a / 2) * r := by
    conv_rhs => rhs; rw [← Real.rpow_one r]
    rw [← Real.rpow_add hr]
    congr 1
    dsimp only [b₁]
    ring
  have he₂ : r ^ b₂ = r ^ (1 - a) * r := by
    conv_rhs => rhs; rw [← Real.rpow_one r]
    rw [← Real.rpow_add hr]
    congr 1
    dsimp only [b₂]
    ring
  refine hbound.trans ?_
  rw [he₁, he₂]
  calc
    _ ≤ T₀ + (E * (r ^ (-a / 2) * r * max (L b₁) (L b₂)) +
      F * (r ^ (1 - a) * r * max (L b₁) (L b₂))) * (2 * c * D) := by
      have hEr : 0 ≤ E * (r ^ (-a / 2) * r) := by positivity
      have hFr : 0 ≤ F * (r ^ (1 - a) * r) := by positivity
      refine add_le_add le_rfl (mul_le_mul_of_nonneg_right ?_ (by positivity))
      have h := add_le_add (mul_le_mul_of_nonneg_left (le_max_left (L b₁) (L b₂)) hEr)
        (mul_le_mul_of_nonneg_left (le_max_right (L b₁) (L b₂)) hFr)
      simpa only [mul_assoc] using h
    _ = T₀ + (2 * c * max (L b₁) (L b₂)) *
      (E * r ^ (-a / 2) + F * r ^ (1 - a)) * (r * D) := by ring
    _ ≤ T₀ + (2 * c * max (L b₁) (L b₂)) *
      (E * r ^ (-a / 2) + F * r ^ (1 - a)) * (T + r * D) := by
      apply add_le_add le_rfl
      exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hT) (by positivity)
    _ = _ := by dsimp only [T₀, C]; ring

end SpontaneousStochasticity.Domain
