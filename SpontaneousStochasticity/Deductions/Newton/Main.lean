module

public import SpontaneousStochasticity.Deductions.Newton.LogModulus
public import SpontaneousStochasticity.Newton.Divergence

/-! # The Newtonian divergence lift and its Hölder estimate -/

public section

open Homogenization MeasureTheory WithLp Function Set
open SpontaneousStochasticity.Newton
open scoped ENNReal

namespace SpontaneousStochasticity.Deductions.Newton

/-- The scalar estimate converting the logarithmic modulus to a power modulus. -/
theorem logarithm_to_power {t s : ℝ} (ht : 1 ≤ t) (hs : 0 < s) (hs' : s < 1) :
    1 + max 0 (Real.log t) ≤ (2 / (1 - s)) * t ^ (1 - s) := by
  have hp : 0 < 1 - s := sub_pos.mpr hs'
  have hlog := Real.log_le_rpow_div (zero_le_one.trans ht) hp
  have hpow : 1 ≤ t ^ (1 - s) := Real.one_le_rpow ht hp.le
  rw [max_eq_right (Real.log_nonneg ht)]
  have hone : 1 ≤ t ^ (1 - s) / (1 - s) := by
    apply (le_div_iff₀ hp).2
    linarith only [hs, hpow]
  linarith only [hlog, hone, show 2 / (1 - s) * t ^ (1 - s) =
    2 * (t ^ (1 - s) / (1 - s)) by ring]

private theorem scaled_power_identity {a r s : ℝ} (ha : 0 < a) (hr : 0 < r) :
    a ^ s * r * (a / r) ^ (1 - s) = a * r ^ s := by
  calc
    _ = (a ^ s * a ^ (1 - s)) * (r / r ^ (1 - s)) := by
      rw [Real.div_rpow ha.le hr.le]
      ring
    _ = a * (r / r ^ (1 - s)) := by
      rw [← Real.rpow_add ha, show s + (1 - s) = 1 by ring, Real.rpow_one]
    _ = _ := by
      have h := Real.rpow_sub hr 1 (1 - s)
      rw [show (1 : ℝ) - (1 - s) = s by ring, Real.rpow_one] at h
      rw [h]

/-- The scaled Hölder seminorm bound of Lemma 3.7, with the dimension constant
chosen uniformly before the exponent, cube and load. -/
theorem newton_field_scaled_holder (d : ℕ) (hd : 2 ≤ d) :
    ∃ C : ℝ, 0 < C ∧ ∀ (z : Vec d) (M : ℤ) (b : Vec d → ℝ),
      MemLp b ∞ (volume.restrict (openCube z ((3 : ℝ) ^ M))) →
      ∀ s : ℝ, 0 < s → s < 1 →
      ∀ x ∈ closure (openCube z ((3 : ℝ) ^ M)),
      ∀ x' ∈ closure (openCube z ((3 : ℝ) ^ M)),
        ((3 : ℝ) ^ (s * (M : ℝ))) *
          ‖newtonField z ((3 : ℝ) ^ M) b x - newtonField z ((3 : ℝ) ^ M) b x'‖ ≤
        (C / (1 - s)) * (3 : ℝ) ^ M * lpNorm b ∞
          (volume.restrict (openCube z ((3 : ℝ) ^ M))) *
          ‖(toLp 2 (x - x') : EuclideanSpace ℝ (Fin d))‖ ^ s := by
  obtain ⟨C, hC, hlog⟩ := logModulus d hd
  let K := 2 * C + 2 * (d + 1)
  have hK : 0 < K := by dsimp [K]; positivity
  refine ⟨K, hK, ?_⟩
  intro z M b hb s hs hs' x hx x' hx'
  rw [mul_comm s (M : ℝ), Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3), Real.rpow_intCast]
  let a := (3 : ℝ) ^ M
  let B := lpNorm b ∞ (volume.restrict (openCube z a))
  let r := ‖(toLp 2 (x - x') : EuclideanSpace ℝ (Fin d))‖
  have ha : 0 < a := zpow_pos (by norm_num) _
  have hB : 0 ≤ B := lpNorm_nonneg
  have hp : 0 < 1 - s := sub_pos.mpr hs'
  have hr0 : 0 ≤ r := norm_nonneg _
  change a ^ s * ‖newtonField z a b x - newtonField z a b x'‖ ≤ K / (1 - s) * a * B * r ^ s
  by_cases hr : r = 0
  · have he : x = x' := sub_eq_zero.mp ((toLp_eq_zero 2).mp (norm_eq_zero.mp hr))
    subst x'
    simp [r, Real.zero_rpow hs.ne']
  have hrp : 0 < r := lt_of_le_of_ne hr0 (Ne.symm hr)
  by_cases h : r ≤ a
  · have hscalar := logarithm_to_power ((one_le_div hrp).2 h) hs hs'
    have hmod := hlog z a b ha hb x hx x' hx'
    have hKC : 2 * C ≤ K := by dsimp [K]; linarith [Nat.cast_nonneg (α := ℝ) d]
    calc
      _ ≤ a ^ s * (C * r * (1 + max 0 (Real.log (a / r))) * B) :=
        mul_le_mul_of_nonneg_left hmod (Real.rpow_nonneg ha.le _)
      _ ≤ a ^ s * (C * r * ((2 / (1 - s)) * (a / r) ^ (1 - s)) * B) := by gcongr
      _ = (2 * C / (1 - s)) * B * (a ^ s * r * (a / r) ^ (1 - s)) := by ring
      _ = (2 * C / (1 - s)) * a * B * r ^ s := by rw [scaled_power_identity ha hrp]; ring
      _ ≤ _ := by gcongr
  · have hsize := (norm_sub_le (newtonField z a b x) (newtonField z a b x')).trans
        (add_le_add (newton_field_norm_le (by omega : 0 < d) ha hb hx)
          (newton_field_norm_le (by omega : 0 < d) ha hb hx'))
    have hpow := Real.rpow_le_rpow ha.le (le_of_not_ge h) hs.le
    have hKD : 2 * (d + 1) ≤ K / (1 - s) := by
      apply (le_div_iff₀ hp).2
      dsimp [K]
      nlinarith only [hC, hs, mul_nonneg (Nat.cast_nonneg (α := ℝ) d) hs.le]
    calc
      _ ≤ a ^ s * (2 * (d + 1) * a * B) :=
        mul_le_mul_of_nonneg_left (hsize.trans_eq (by ring)) (Real.rpow_nonneg ha.le _)
      _ ≤ r ^ s * (2 * (d + 1) * a * B) := by gcongr
      _ = (2 * (d + 1)) * a * B * r ^ s := by ring
      _ ≤ _ := by gcongr

/-- Lemma 3.7. The Newtonian field of a bounded load has the prescribed weak
divergence and satisfies the size and Hölder bounds with one dimension-only constant. -/
theorem newtonian_field (d : ℕ) (hd : 2 ≤ d) :
    ∃ C : ℝ, 0 < C ∧ ∀ (z : Vec d) (M : ℤ) (b : Vec d → ℝ),
      let a := (3 : ℝ) ^ M
      let Q := openCube z a
      let F := newtonField z a b
      let μ := volume.restrict Q
      MemLp b ∞ μ →
      (∀ φ : Vec d → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ → tsupport φ ⊆ Q →
        (∫ x in Q, fderiv ℝ φ x (ofLp (F x))) = -(∫ x in Q, b x * φ x)) ∧
      MemLp F ∞ μ ∧
      lpNorm F ∞ μ ≤ C * a * lpNorm b ∞ μ ∧
      ∀ s : ℝ, 0 < s → s < 1 → ∀ x ∈ closure Q, ∀ x' ∈ closure Q,
        (3 : ℝ) ^ (s * (M : ℝ)) * ‖F x - F x'‖ ≤
          (C / (1 - s)) * a * lpNorm b ∞ μ *
            ‖(toLp 2 (x - x') : EuclideanSpace ℝ (Fin d))‖ ^ s := by
  obtain ⟨C₀, hC₀, h₀⟩ := newton_field_divergence_and_size d hd
  obtain ⟨C₁, _, h₁⟩ := newton_field_scaled_holder d hd
  refine ⟨max C₀ C₁, hC₀.trans_le (le_max_left _ _), ?_⟩
  intro z M b a Q F μ hb
  have ha : 0 ≤ a := zpow_nonneg (by norm_num) _
  have hB : 0 ≤ lpNorm b ∞ μ := lpNorm_nonneg
  obtain ⟨hdiv, hF, hsize⟩ := h₀ z M b hb
  refine ⟨hdiv, hF, hsize.trans ?_, ?_⟩
  · exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_left C₀ C₁) ha) hB
  · intro s hs hs' x hx x' hx'
    refine (h₁ z M b hb s hs hs' x hx x' hx').trans ?_
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (le_max_right C₀ C₁)
          (sub_nonneg.mpr hs'.le)) ha) hB) (Real.rpow_nonneg (norm_nonneg _) _)

end SpontaneousStochasticity.Deductions.Newton
