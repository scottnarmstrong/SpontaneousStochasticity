module

public import Homogenization.Ambient.CoefficientFieldHilbert
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Homogenization.Ambient.BlockMatrix

/-! # Pointwise absorption in the localized energy estimate -/

public section

namespace SpontaneousStochasticity.UniformRates.LevelEnergy

open Homogenization
open scoped Real

/-- The factor 2π comes from the gradient of the cutoff. -/
@[expose] noncomputable def energyConstant (K : ℝ) : ℝ := (8 * K ^ 2 + 2) * (2 * π) ^ 2 + 4

theorem energyConstant_pos (K : ℝ) : 0 < energyConstant K := by
  unfold energyConstant
  positivity

private theorem absorb {X Y J A K : ℝ}
    (h : X ^ 2 ≤ J + A * X + 2 * Y * (K * X + A)) :
    X ^ 2 ≤ 2 * J + ((8 * K ^ 2 + 2) * Y ^ 2 + 4 * A ^ 2) := by
  linarith only [h, sq_nonneg (X / 2 - A), sq_nonneg (X / 2 - 2 * K * Y),
    sq_nonneg (A - Y)]

private theorem weighted_estimate {P J₀ J₁ K A e m D : ℝ}
    (hP : 0 ≤ P) (hA : 0 ≤ A) (he : |e| ≤ 1) (hm : 0 ≤ m)
    (hD : 0 ≤ D) (h₀ : P ^ 2 ≤ J₀ + A * P) (h₁ : |J₁| ≤ (K * P + A) * D) :
    e ^ 2 * P ^ 2 ≤ 2 * (e ^ 2 * J₀ + 2 * e * m * J₁) +
      ((8 * K ^ 2 + 2) * (D * m) ^ 2 + 4 * A ^ 2) := by
  have hmain : (|e| * P) ^ 2 ≤ e ^ 2 * J₀ + A * (|e| * P) := by
    rw [mul_pow, sq_abs]
    refine (mul_le_mul_of_nonneg_left h₀ (sq_nonneg e)).trans ?_
    rw [mul_add, add_le_add_iff_left]
    have he' : e ^ 2 ≤ |e| := by
      simpa only [← sq, sq_abs, mul_one] using mul_le_mul_of_nonneg_left he (abs_nonneg e)
    exact (mul_le_mul_of_nonneg_right he' (mul_nonneg hA hP)).trans_eq (by ring)
  have hcross : -(2 * e * m * J₁) ≤ 2 * (D * m) * (K * (|e| * P) + A) := by
    refine (neg_le_abs _).trans ?_
    rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg hm, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    calc
      _ ≤ 2 * |e| * m * ((K * P + A) * D) :=
        mul_le_mul_of_nonneg_left h₁ (by positivity)
      _ = 2 * (D * m) * (K * (|e| * P) + |e| * A) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (add_le_add le_rfl (mul_le_of_le_one_left hA he)) (by positivity)
  have h := absorb (X := |e| * P) (Y := D * m) (A := A) (K := K)
    (J := e ^ 2 * J₀ + 2 * e * m * J₁) (by linarith only [hmain, hcross])
  rwa [mul_pow, sq_abs] at h

/-- The active-level gradient is bounded by the test pairing and two
errors, one from the cutoff and one from the bounded load. -/
theorem pointwise {d : ℕ} (F p q : Vec d) {K A e m D : ℝ}
    (hK : 0 ≤ K) (hA : 0 ≤ A) (he : |e| ≤ 1) (hm : 0 ≤ m) (hD : 0 ≤ D)
    (hq : ‖HilbertVec.ofVec q‖ ≤ 2 * π * D)
    (hf : ‖HilbertVec.ofVec F‖ ≤ K * ‖HilbertVec.ofVec p‖ + A)
    (hp : ‖HilbertVec.ofVec p‖ ^ 2 ≤ vecDot F p + A * ‖HilbertVec.ofVec p‖) :
    e ^ 2 * vecNormSq p ≤ 2 * vecDot F (e ^ 2 • p + (2 * e * m) • q) +
      energyConstant K * (D ^ 2 * m ^ 2 + A ^ 2) := by
  have hq' := (abs_real_inner_le_norm (HilbertVec.ofVec F) (HilbertVec.ofVec q)).trans
    (mul_le_mul hf hq (norm_nonneg _) (by positivity))
  rw [HilbertVec.inner_def, HilbertVec.toVec_ofVec, HilbertVec.toVec_ofVec] at hq'
  have h := weighted_estimate (norm_nonneg _) hA he hm (by positivity) hp hq'
  rw [HilbertVec.norm_sq_ofVec] at h
  rw [vecDot_add_right, vecDot_smul_right, vecDot_smul_right]
  refine h.trans (add_le_add le_rfl ?_)
  unfold energyConstant
  linarith only [mul_nonneg (sq_nonneg D) (sq_nonneg m),
    mul_nonneg (mul_nonneg (show 0 ≤ 8 * K ^ 2 + 2 by positivity)
      (sq_nonneg (2 * π))) (sq_nonneg A)]

end SpontaneousStochasticity.UniformRates.LevelEnergy
