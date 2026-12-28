module

public import SpontaneousStochasticity.Defect.DefectMoments
import SpontaneousStochasticity.Defect.ExceptionalLp
import SpontaneousStochasticity.Defect.TailPrefactor

/-! # From the Step 3 tail and the fourth-order envelope to moment decay -/

public section

namespace SpontaneousStochasticity.Defect

open MeasureTheory
open scoped ENNReal

/-- A tail at twice the target algebraic rate and a uniform L²ᵖ envelope
give the Lᵖ algebraic rate, including the first four scales. -/
theorem finiteCutoff_moment_decay_of_tail {D C c e p B : ℝ} (hD : 0 < D) (hC : 0 < C)
    (hc : 0 < c) (he : 0 < e) (hp : 1 ≤ p) (hB : 0 ≤ B) :
    ∃ B' : ℝ, 0 < B' ∧ ∀ {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
      [IsProbabilityMeasure μ] {X : Ω → ℝ} (_hX : AEStronglyMeasurable X μ) (n : ℕ),
      (_h₂ : eLpNorm X (ENNReal.ofReal (2 * p)) μ ≤ ENNReal.ofReal B) →
      (_hTail : 4 ≤ n →
        μ.real {ω | D * (3 : ℝ) ^ (-2 * e * (n : ℝ)) < ‖X ω‖} ≤
          C * Real.exp (-c * (3 : ℝ) ^ (c * (n : ℝ)))) →
      eLpNorm X (ENNReal.ofReal p) μ ≤ ENNReal.ofReal (B' * (3 : ℝ) ^ (-e * (n : ℝ))) := by
  have hp₂ : 0 < (2 * p : ℝ) := by linarith
  obtain ⟨L, hL, habs⟩ := finiteCutoff_absorb_geometric_prefactor he hc (div_pos hc hp₂)
  let A := B * C ^ (1 / (2 * p)) * L
  let S := B * (3 : ℝ) ^ (4 * e)
  have hA : 0 ≤ A := mul_nonneg (mul_nonneg hB (by positivity)) hL.le
  have hS : 0 ≤ S := mul_nonneg hB (by positivity)
  refine ⟨D + A + S, add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg hD hA) hS, ?_⟩
  intro Ω _ μ _ X hX n h₂ hTail
  let z := (3 : ℝ) ^ (-e * (n : ℝ))
  have hz : 0 < z := by dsimp only [z]; positivity
  have hn := Nat.cast_nonneg (α := ℝ) n
  by_cases hn₄ : 4 ≤ n
  · let E := {ω | D * (3 : ℝ) ^ (-2 * e * (n : ℝ)) < ‖X ω‖}
    let ε := C * Real.exp (-c * (3 : ℝ) ^ (c * (n : ℝ)))
    have hε : 0 ≤ ε := by dsimp only [ε]; positivity
    have hu : 0 ≤ D * (3 : ℝ) ^ (-2 * e * (n : ℝ)) := by positivity
    have hY : eLpNorm (fun ω => ‖X ω‖) (ENNReal.ofReal (2 * p)) μ ≤ ENNReal.ofReal B := by
      rwa [eLpNorm_norm]
    have hsplit := finiteCutoff_good_bad_eLpNorm hX hX.norm E hp hu hB hε
      (fun ω hω => le_of_not_gt hω) (fun _ => le_rfl) hY (hTail hn₄)
    refine hsplit.trans (ENNReal.ofReal_le_ofReal ?_)
    have hgood : D * (3 : ℝ) ^ (-2 * e * (n : ℝ)) ≤ D * z :=
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le (by norm_num)
        (by nlinarith only [mul_nonneg he.le hn])) hD.le
    have hpow : ε ^ (1 / (2 * p)) = C ^ (1 / (2 * p)) *
        Real.exp (-(c / (2 * p)) * (3 : ℝ) ^ (c * (n : ℝ))) := by
      dsimp only [ε]
      rw [Real.mul_rpow hC.le (Real.exp_pos _).le, ← Real.exp_mul]
      congr 2
      ring
    have hbad : B * ε ^ (1 / (2 * p)) ≤ A * z := by
      have hh := (habs n).trans (mul_le_of_le_one_right hL.le (Real.exp_le_one_iff.mpr
        (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) (by positivity))))
      have hz' : z⁻¹ = (3 : ℝ) ^ (e * (n : ℝ)) := by
        dsimp only [z]
        rw [← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 3)]
        congr 1
        ring
      rw [← hz', ← div_eq_inv_mul] at hh
      have hh' := (div_le_iff₀ hz).mp hh
      rw [hpow]
      have h := mul_le_mul_of_nonneg_left hh' (mul_nonneg hB (Real.rpow_nonneg hC.le (1 / (2 * p))))
      dsimp only [A]
      linarith only [h]
    exact (add_le_add hgood hbad).trans (by nlinarith only [mul_nonneg hS hz.le])
  · have h43 : (n : ℝ) ≤ 4 := by exact_mod_cast (show n ≤ 4 by omega)
    have hsz : B ≤ S * z := by
      dsimp only [S, z]
      rw [mul_assoc, ← Real.rpow_add (by norm_num : (0 : ℝ) < 3)]
      exact le_mul_of_one_le_right hB (Real.one_le_rpow (by norm_num)
        (by nlinarith only [mul_nonneg he.le (sub_nonneg.mpr h43)]))
    exact ((eLpNorm_le_eLpNorm_of_exponent_le (ENNReal.ofReal_le_ofReal (by linarith))).trans h₂).trans
      (ENNReal.ofReal_le_ofReal (hsz.trans (by nlinarith only [mul_nonneg hA hz.le, mul_nonneg hD.le hz.le])))

end SpontaneousStochasticity.Defect
