module

public import Homogenization.Ambient.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Taylor

/-!
# Taylor expansion along a displacement

A bounded third Fréchet derivative gives a cubic bound on the error in
the quadratic expansion, uniformly over starting points.
-/

public section

namespace SpontaneousStochasticity.Brown

open Homogenization Set

variable {d : ℕ}

private theorem brownian_iteratedDeriv_line {f : Vec d → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f)
    (x v : Vec d) (s : ℝ) (n : ℕ) :
    iteratedDeriv n (fun t : ℝ => f (x + t • v)) s =
      iteratedFDeriv ℝ n f (x + s • v) (fun _ => v) := by
  let L : ℝ →L[ℝ] Vec d := (ContinuousLinearMap.id ℝ ℝ).smulRight v
  let g : Vec d → ℝ := fun w => f (x + w)
  have hg : ContDiff ℝ (⊤ : ℕ∞) g := hf.comp (contDiff_const.add contDiff_id)
  change iteratedDeriv n (g ∘ L) s = _
  rw [iteratedDeriv_eq_iteratedFDeriv, L.iteratedFDeriv_comp_right hg s (by simp)]
  simp only [ContinuousMultilinearMap.compContinuousLinearMap_apply]
  change iteratedFDeriv ℝ n g (s • v) (fun _ => (1 : ℝ) • v) = _
  rw [iteratedFDeriv_comp_add_left]
  simp only [one_smul]

/-- A uniform Taylor bound for the quadratic approximation to a smooth test. -/
theorem brownian_taylor_remainder {f : Vec d → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f)
    {M : ℝ} (hM : ∀ x, ‖iteratedFDeriv ℝ 3 f x‖ ≤ M) (x v : Vec d) :
    ‖f (x + v) - f x - fderiv ℝ f x v -
      (1 / 2 : ℝ) * iteratedFDeriv ℝ 2 f x (fun _ => v)‖ ≤ M * ‖v‖ ^ 3 / 2 := by
  let F (s : ℝ) := f (x + s • v)
  have hF : ContDiff ℝ (⊤ : ℕ∞) F :=
    hf.comp (contDiff_const.add (contDiff_id.smul contDiff_const))
  have hWithin (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) (n : ℕ) :
      iteratedDerivWithin n F (Icc (0 : ℝ) 1) s =
        iteratedFDeriv ℝ n f (x + s • v) (fun _ => v) := by
    rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc zero_lt_one)
      (hF.of_le (by simp)).contDiffAt hs]
    exact brownian_iteratedDeriv_line hf x v s n
  have hn : ∀ s ∈ Icc (0 : ℝ) 1, ‖iteratedDerivWithin 3 F (Icc (0 : ℝ) 1) s‖ ≤ M * ‖v‖ ^ 3 := by
    intro s hs
    rw [hWithin s hs]
    calc
      _ ≤ ‖iteratedFDeriv ℝ 3 f (x + s • v)‖ * ∏ _i : Fin 3, ‖v‖ :=
        (iteratedFDeriv ℝ 3 f (x + s • v)).le_opNorm _
      _ ≤ _ := by
        simpa only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] using
          mul_le_mul_of_nonneg_right (hM _) (pow_nonneg (norm_nonneg v) 3)
  have h := taylor_mean_remainder_bound (n := 2) (by norm_num : (0 : ℝ) ≤ 1)
    (hF.of_le (by simp)).contDiffOn (by norm_num : (1 : ℝ) ∈ Icc 0 1) hn
  have h₀ : (0 : ℝ) ∈ Icc 0 1 := by norm_num
  have hp : taylorWithinEval F 2 (Icc 0 1) 0 1 =
      f x + fderiv ℝ f x v + (1 / 2 : ℝ) * iteratedFDeriv ℝ 2 f x (fun _ => v) := by
    rw [taylorWithinEval_succ F 1, taylorWithinEval_succ F 0, taylor_within_zero_eval]
    rw [hWithin 0 h₀, hWithin 0 h₀]
    simp only [F, zero_smul, add_zero, Nat.zero_add]
    norm_num
    exact iteratedFDeriv_one_apply (fun _ => v)
  rw [hp, show F 1 = f (x + v) by simp [F]] at h
  convert h using 1
  · congr 1
    ring
  · norm_num

end SpontaneousStochasticity.Brown
