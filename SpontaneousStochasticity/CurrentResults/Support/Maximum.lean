module

public import SpontaneousStochasticity.CurrentResults.Interfaces.Variational

/-! # Maximizing the squared pairing over Dirichlet trials -/

public section

namespace SpontaneousStochasticity.CurrentResults

open Yaglom Homogenization
open scoped ENNReal

namespace Support

variable {H V : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]

private theorem pairing_sq_le (x p : H) (y b : V) (hu : ‖p‖ ^ 2 + ‖b‖ ^ 2 ≤ 1) :
    (inner ℝ x p + inner ℝ y b) ^ 2 ≤ ‖x‖ ^ 2 + ‖y‖ ^ 2 := by
  calc
    _ ≤ (‖x‖ * ‖p‖ + ‖y‖ * ‖b‖) ^ 2 := by
      rw [← sq_abs]
      exact (sq_le_sq₀ (abs_nonneg _) (by positivity)).mpr
        ((abs_add_le _ _).trans (add_le_add (abs_real_inner_le_norm x p)
          (abs_real_inner_le_norm y b)))
    _ ≤ (‖x‖ ^ 2 + ‖y‖ ^ 2) * (‖p‖ ^ 2 + ‖b‖ ^ 2) := by
      nlinarith only [sq_nonneg (‖x‖ * ‖b‖ - ‖y‖ * ‖p‖)]
    _ ≤ _ := mul_le_of_le_one_right (by positivity) hu

private theorem exists_maximizer (x : H) (y : V) :
    ∃ (p : H) (b : V), ‖p‖ ^ 2 + ‖b‖ ^ 2 ≤ 1 ∧
      (inner ℝ x p + inner ℝ y b) ^ 2 = ‖x‖ ^ 2 + ‖y‖ ^ 2 := by
  rcases (show 0 ≤ ‖x‖ ^ 2 + ‖y‖ ^ 2 by positivity).eq_or_lt with h | h
  · exact ⟨0, 0, by simp, by simp [← h]⟩
  let r := Real.sqrt (‖x‖ ^ 2 + ‖y‖ ^ 2)
  have hr : 0 < r := Real.sqrt_pos.2 h
  have he : r ^ 2 = ‖x‖ ^ 2 + ‖y‖ ^ 2 := Real.sq_sqrt h.le
  refine ⟨r⁻¹ • x, r⁻¹ • y, ?_, ?_⟩
  · rw [norm_smul, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr),
      mul_pow, mul_pow, ← mul_add, ← he, inv_pow, inv_mul_cancel₀ (pow_ne_zero 2 hr.ne')]
  · rw [real_inner_smul_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
      real_inner_self_eq_norm_sq, ← mul_add, ← he, sq r, ← mul_assoc, inv_mul_cancel₀ hr.ne',
      one_mul, sq]

variable [CompleteSpace H] [CompleteSpace V]

private theorem adjoint_sq_sum (R : H →L[ℝ] H) (T : V →L[ℝ] H)
    (hD : T.comp T.adjoint = dissipationOperator ⟨1, one_pos⟩ R) (h : H) :
    ‖R.adjoint h‖ ^ 2 + ‖T.adjoint h‖ ^ 2 = inner ℝ h (R h) := by
  have he := congrArg (fun A : H →L[ℝ] H => inner ℝ h (A h)) hD
  simp only [dissipationOperator, ContinuousLinearMap.comp_apply, sub_apply,
    smul_apply, add_apply, inner_sub_right,
    real_inner_smul_right, inner_add_right] at he
  rw [← ContinuousLinearMap.adjoint_inner_left T, real_inner_self_eq_norm_sq,
    ContinuousLinearMap.adjoint_inner_right R, real_inner_comm h (R h),
    ← ContinuousLinearMap.adjoint_inner_left R (R.adjoint h), real_inner_self_eq_norm_sq] at he
  linarith only [he]

private theorem pairing_image (R : H →L[ℝ] H) (T : V →L[ℝ] H) (h p : H) (b : V) :
    inner ℝ h (R p + T b) = inner ℝ (R.adjoint h) p + inner ℝ (T.adjoint h) b := by
  rw [inner_add_right, ContinuousLinearMap.adjoint_inner_left, ContinuousLinearMap.adjoint_inner_left]

end Support

open Support

/-- Lemma 10.7. The viscous resolvent gives the attained maximum of the squared
pairing on the unit ball of trials. -/
theorem trialSupport (hres : loadsResidualsStmt) : trialSupportStmt := by
  intro d _ hd γ hg k M ν Q one R h
  obtain ⟨T, _, hb, hcoord, honto, _, hD, _⟩ := hres d hd γ hg k M one ν
  let U := (Q : Set (Vec d))
  let A : ScalarL2 U →L[ℝ] ScalarL2 U := R
  change IsGreatest _ (inner ℝ h (A h))
  have he := adjoint_sq_sum A T hD h
  constructor
  · obtain ⟨p, b, hu, hm⟩ := exists_maximizer (A.adjoint h) (T.adjoint h)
    obtain ⟨t, hl, hr, hv⟩ := honto p b
    refine ⟨t, ?_, ?_⟩
    · rw [(hcoord t b hr).2, hl]
      simp only [one, inv_one, one_mul, ENNReal.ofReal_le_one]
      exact hu
    · change potential t = A p + T b at hv
      rw [hv, pairing_image A T h p b, hm, he]
  · rintro _ ⟨t, ht, rfl⟩
    obtain ⟨b, hr, _⟩ := hb t
    obtain ⟨hv, hc⟩ := hcoord t b hr
    rw [hc] at ht
    change potential t = A (load one t) + T b at hv
    rw [hv, pairing_image A T h (load one t) b, ← he]
    exact pairing_sq_le _ _ _ _ (by simpa only [one, inv_one, one_mul, ENNReal.ofReal_le_one] using ht)

end SpontaneousStochasticity.CurrentResults
