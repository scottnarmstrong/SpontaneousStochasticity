module

public import SpontaneousStochasticity.Sharp.Interfaces
import Mathlib.Analysis.Calculus.ContDiff.Bounds

/-! # Bounds for differentiated coordinate Laplacians -/

public section

namespace SpontaneousStochasticity.Sharp.Heat

open Homogenization

noncomputable section

variable {d : ℕ}

/-- A coordinate derivative consumes one order of the Fréchet derivative budget. -/
theorem coordDeriv_iterated_norm_le (f : Vec d → ℝ)
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (n : ℕ) (i : Fin d) (x : Vec d) :
    ‖iteratedFDeriv ℝ n (euclideanCoordDeriv i f) x‖ ≤
      ‖iteratedFDeriv ℝ (n + 1) f x‖ := by
  have hfd : ContDiff ℝ (⊤ : ℕ∞) (fderiv ℝ f) :=
    hf.fderiv_right (by simp)
  have h := norm_iteratedFDeriv_clm_apply_const (c := basisVec i)
    (hfd.contDiffAt (x := x)) (by simp : (n : WithTop ℕ∞) ≤ ↑(⊤ : ℕ∞))
  rw [norm_iteratedFDeriv_fderiv, show ‖basisVec i‖ = 1 by rw [basisVec, Pi.norm_single, norm_one],
    one_mul] at h
  exact h

/-- Two coordinate derivatives consume two orders of the Fréchet derivative budget. -/
theorem coordSecond_iterated_norm_le (f : Vec d → ℝ)
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (n : ℕ) (i : Fin d) (x : Vec d) :
    ‖iteratedFDeriv ℝ n (euclideanCoordSecondDeriv i i f) x‖ ≤
      ‖iteratedFDeriv ℝ (n + 2) f x‖ := by
  exact (coordDeriv_iterated_norm_le _ (contDiff_euclideanCoordDeriv hf i) n i x).trans
    (coordDeriv_iterated_norm_le f hf (n+1) i x)

/-- The differentiated coordinate Laplacian is bounded by the higher derivative times the dimension. -/
theorem laplacian_iterated_norm_le (f : Vec d → ℝ)
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (n : ℕ) (x : Vec d) :
    ‖iteratedFDeriv ℝ n (euclideanCoordLaplacian f) x‖ ≤
      d * ‖iteratedFDeriv ℝ (n + 2) f x‖ := by
  unfold euclideanCoordLaplacian
  rw [iteratedFDeriv_fun_sum_apply (fun i _ =>
    ((contDiff_euclideanCoordSecondDeriv hf i i).of_le (by simp : (n : WithTop ℕ∞) ≤ ↑(⊤ : ℕ∞))).contDiffAt)]
  calc
    _ ≤ ∑ i : Fin d, ‖iteratedFDeriv ℝ n (euclideanCoordSecondDeriv i i f) x‖ := norm_sum_le _ _
    _ ≤ ∑ _ : Fin d, ‖iteratedFDeriv ℝ (n+2) f x‖ :=
      Finset.sum_le_sum fun i _ => coordSecond_iterated_norm_le f hf n i x
    _ = _ := by simp

end
end SpontaneousStochasticity.Sharp.Heat
