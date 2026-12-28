module

public import SpontaneousStochasticity.LocalBlock.FractionalLoad
import all SpontaneousStochasticity.LocalBlock.FinePairNorm

/-! # The fractional load budget at the parent and comparison scales -/

public section

namespace SpontaneousStochasticity.LocalBlock

open MeasureTheory Homogenization
open Homogenization.Book.Ch03.ABK26
open Pairing
open scoped ENNReal

/-- A load bounded in the scaled Hölder seminorm at scale (n) gives the
normalized order-three-eighths budget on any contained cube of scale at
most (n+3). The extra powers of (3) are independent of all scales. -/
theorem localBlock_normalizedFractionalLoad (d : ℕ) [NeZero d] :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (n j : ℤ), j ≤ n + 3 →
      ∀ (β σ B : ℝ), 0 < β → β ≤ 1 / 4 → 0 < σ → 0 ≤ B →
      ∀ (z : Vec d) (U : Set (Vec d)) (F : Vec d → Vec d),
        let Q := openCube z ((3 : ℝ) ^ j)
        let Q₀ := originCube d j
        let s : FractionalOrder := ⟨3 / 8, by norm_num⟩
        let g := fun x => F (x + z)
        Q ⊆ U → ContinuousOn F (closure U) →
        ENNReal.ofReal (σ⁻¹ * (3 : ℝ) ^ ((1 - β) * (n : ℝ))) *
            pairingHolderSeminormOn U (1 - β) (HilbertVec.ofVec ∘ F) ≤ ENNReal.ofReal B →
        MemCubeEuclideanFullWsp Q₀ s FiniteLpExponent.two g ∧
        ENNReal.ofReal (σ⁻¹ * (3 : ℝ) ^ ((3 / 8 : ℝ) * (j : ℝ))) *
          cubeEuclideanWspESeminorm Q₀ s FiniteLpExponent.two g ≤ ENNReal.ofReal (C * B) := by
  obtain ⟨D, hD, hfrac⟩ := localBlock_centeredFractionalLoad d
  refine ⟨27 * D.toReal, by positivity, ?_⟩
  intro n j hj β σ B hβ hβ₁ hσ hB z U F Q Q₀ s g hQU hF hLoad
  let L := pairingHolderSeminormOn U (1 - β) (HilbertVec.ofVec ∘ F)
  let K := pairingHolderSeminormOn Q (1 - β) (HilbertVec.ofVec ∘ F)
  let c := σ⁻¹ * (3 : ℝ) ^ ((1 - β) * (n : ℝ))
  have hc : 0 < c := by dsimp only [c]; positivity
  have hc₀ : ENNReal.ofReal c ≠ 0 := (ENNReal.ofReal_pos.mpr hc).ne'
  have hL : L < ⊤ := by
    refine lt_top_iff_ne_top.mpr (fun he => ?_)
    change ENNReal.ofReal c * L ≤ ENNReal.ofReal B at hLoad
    rw [he, ENNReal.mul_top hc₀] at hLoad
    exact ENNReal.ofReal_lt_top.not_ge hLoad
  have hKL : K ≤ L := localBlock_holderSeminorm_restrict hQU _ _
  obtain ⟨hg, hnorm⟩ := hfrac j z β hβ hβ₁ F (hF.mono (closure_mono hQU)) (hKL.trans_lt hL)
  refine ⟨hg, ?_⟩
  let e := cubeEuclideanWspESeminorm Q₀ s FiniteLpExponent.two g
  have hscaled : ENNReal.ofReal ((3 : ℝ) ^ ((3 / 8 : ℝ) * (j : ℝ))) * e ≤
      D * (ENNReal.ofReal ((3 : ℝ) ^ ((1 - β) * (j : ℝ))) * K) := by
    have hh : ∀ a : ℝ, ((3 : ℝ) ^ j) ^ a = (3 : ℝ) ^ (a * (j : ℝ)) := fun a => by
      rw [← Real.rpow_intCast_mul (by norm_num : (0 : ℝ) ≤ 3), mul_comm]
    have hn := (le_add_left (le_refl
      (ENNReal.ofReal (((3 : ℝ) ^ j) ^ (3 / 8 : ℝ)) * e))).trans hnorm
    rwa [hh, hh] at hn
  have hscale : (3 : ℝ) ^ ((1 - β) * (j : ℝ)) ≤ 27 * (3 : ℝ) ^ ((1 - β) * (n : ℝ)) := by
    have hα : 0 ≤ 1 - β := by linarith only [hβ₁]
    have hle : (1 - β) * (j : ℝ) ≤ 3 + (1 - β) * (n : ℝ) := by
      have hh := mul_le_mul_of_nonneg_left (Int.cast_le.mpr hj) hα
      push_cast at hh
      nlinarith only [hh, hβ]
    refine (Real.rpow_le_rpow_of_exponent_le (by norm_num) hle).trans_eq ?_
    rw [Real.rpow_add (by norm_num : (0 : ℝ) < 3), Real.rpow_ofNat]
    norm_num
  have hW : ENNReal.ofReal (σ⁻¹ * (3 : ℝ) ^ ((1 - β) * (j : ℝ))) ≤
      (27 : ℝ≥0∞) * ENNReal.ofReal c := by
    rw [← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul (by norm_num)]
    exact ENNReal.ofReal_le_ofReal ((mul_le_mul_of_nonneg_left hscale
      (inv_nonneg.mpr hσ.le)).trans_eq (by dsimp only [c]; ring))
  change ENNReal.ofReal (σ⁻¹ * (3 : ℝ) ^ ((3 / 8 : ℝ) * (j : ℝ))) * e ≤ _
  rw [ENNReal.ofReal_mul (inv_nonneg.mpr hσ.le), mul_assoc]
  calc
    _ ≤ ENNReal.ofReal σ⁻¹ *
        (D * (ENNReal.ofReal ((3 : ℝ) ^ ((1 - β) * (j : ℝ))) * K)) :=
      mul_le_mul_right hscaled _
    _ = D * (ENNReal.ofReal (σ⁻¹ * (3 : ℝ) ^ ((1 - β) * (j : ℝ))) * K) := by
      rw [ENNReal.ofReal_mul (inv_nonneg.mpr hσ.le)]
      ac_rfl
    _ ≤ D * ((27 * ENNReal.ofReal c) * L) := mul_le_mul_right (mul_le_mul' hW hKL) _
    _ = (27 * D) * (ENNReal.ofReal c * L) := by ac_rfl
    _ ≤ (27 * D) * ENNReal.ofReal B := mul_le_mul_right hLoad _
    _ = _ := by
      rw [← ENNReal.ofReal_toReal hD.ne, ← ENNReal.ofReal_ofNat,
        ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by positivity), ENNReal.toReal_ofReal ENNReal.toReal_nonneg]

end SpontaneousStochasticity.LocalBlock
