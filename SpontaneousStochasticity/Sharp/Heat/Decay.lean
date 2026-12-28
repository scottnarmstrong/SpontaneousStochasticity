module

public import SpontaneousStochasticity.Sharp.Interfaces
import Mathlib.Analysis.Calculus.ContDiff.Bounds

/-! # Rapid decay for solutions of a linear logarithmic derivative equation -/

public section

namespace SpontaneousStochasticity.Sharp.Heat

open Homogenization MeasureTheory ProbabilityTheory Set

noncomputable section

variable {d : ℕ}

private theorem linear_growth {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L : Vec d →L[ℝ] E) (j : ℕ) (x : Vec d) :
    ‖iteratedFDeriv ℝ j L x‖ ≤ ‖L‖ * (1+‖x‖) := by
  cases j with
  | zero =>
    rw [norm_iteratedFDeriv_zero]
    exact (L.le_opNorm x).trans (mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_left zero_le_one) (norm_nonneg _))
  | succ j =>
    rw [← norm_iteratedFDeriv_fderiv, show fderiv ℝ L = fun _ => L by
      funext y; exact L.hasFDerivAt.fderiv]
    by_cases hj : j = 0
    · subst j
      rw [norm_iteratedFDeriv_zero]
      exact le_mul_of_one_le_right (norm_nonneg _) (le_add_of_nonneg_right (norm_nonneg _))
    rw [iteratedFDeriv_const_of_ne hj, Pi.zero_apply, norm_zero]
    positivity

/-- If the derivative is the function times a linear form depending linearly
on the point, rapid decay propagates to all derivatives. -/
theorem rapid_decay_of_linear_score (p : Vec d → ℝ)
    (L : Vec d →L[ℝ] Vec d →L[ℝ] ℝ) (hp : ContDiff ℝ (⊤ : ℕ∞) p)
    (hd : fderiv ℝ p = fun x => p x • L x)
    (h0 : ∀ k : ℕ, ∃ C : ℝ, ∀ x, (1+‖x‖)^k * ‖p x‖ ≤ C)
    (n k : ℕ) : ∃ C : ℝ, ∀ x, (1+‖x‖)^k * ‖iteratedFDeriv ℝ n p x‖ ≤ C := by
  induction n using Nat.strong_induction_on generalizing k with
  | h n ih =>
    cases n with
    | zero => simpa only [norm_iteratedFDeriv_zero] using h0 k
    | succ n =>
      have hex (i : ℕ) : ∃ C : ℝ, ∀ x, i ≤ n →
          (1+‖x‖)^(k+1) * ‖iteratedFDeriv ℝ i p x‖ ≤ C := by
        by_cases hi : i ≤ n
        · obtain ⟨C,hC⟩ := ih i (by omega) (k+1)
          exact ⟨C, fun x _ => hC x⟩
        exact ⟨0,fun _ h => (hi h).elim⟩
      choose C hC using hex
      refine ⟨∑ i ∈ Finset.range (n+1), (n.choose i : ℝ) * C i * ‖L‖, fun x => ?_⟩
      rw [← norm_iteratedFDeriv_fderiv, hd]
      have h := norm_iteratedFDeriv_smul_le hp L.contDiff x
        (by simp : (n : WithTop ℕ∞) ≤ ↑(⊤ : ℕ∞))
      refine (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ (1+‖x‖)^k)).trans ?_
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro i hi
      have hin : i ≤ n := by simpa using hi
      calc
        _ ≤ (1+‖x‖)^k * ((n.choose i : ℝ) * ‖iteratedFDeriv ℝ i p x‖ *
            (‖L‖ * (1+‖x‖))) := by gcongr; exact linear_growth L _ x
        _ = (n.choose i : ℝ) * ((1+‖x‖)^(k+1) * ‖iteratedFDeriv ℝ i p x‖) * ‖L‖ := by ring
        _ ≤ _ := by gcongr; exact hC i x hin

end
end SpontaneousStochasticity.Sharp.Heat
