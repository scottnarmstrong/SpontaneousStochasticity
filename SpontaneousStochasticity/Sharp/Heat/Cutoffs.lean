module

public import SpontaneousStochasticity.Sharp.Interfaces
import SpontaneousStochasticity.Classical.CubeGeometry
import Homogenization.Sobolev.Foundations.Cutoff.OpenSet
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! # Smooth cutoffs at fixed ratios of cube side lengths -/

public section

namespace SpontaneousStochasticity.Sharp.Heat

open Homogenization Set
open SpontaneousStochasticity.Classical (openCube_eq_supBall)

noncomputable section

variable {d : ℕ}

/-- A fixed pair of concentric cube ratios has cutoffs whose scaled derivatives are uniformly bounded. -/
theorem exists_scaled_cutoff (α β : ℝ) (hα : 0 < α) (hαβ : α < β) :
    ∃ C : ℝ, 0 < C ∧ ∀ (z : Vec d) (l : ℝ), 0 < l →
      ∃ χ : Vec d → ℝ, interiorTest (openCube z (β * l)) χ ∧
        EqOn χ 1 (openCube z (α * l)) ∧ (∀ x, 0 ≤ χ x ∧ χ x ≤ 1) ∧
        scaledDerivatives l C χ := by
  have hβ : 0 < β := hα.trans hαβ
  let K := Metric.closedBall (0 : Vec d) (α / 2)
  let U := Metric.ball (0 : Vec d) (β / 2)
  obtain ⟨ψ, hψ, h01, hone, hsupp⟩ := exists_contDiff_one_on_compact_tsupport_subset
    (K := K) (U := U) (isCompact_closedBall _ _) (Metric.closedBall_subset_ball (by linarith)) Metric.isOpen_ball
  have hcompact : HasCompactSupport ψ :=
    (isCompact_closedBall (0 : Vec d) (β / 2)).of_isClosed_subset isClosed_closure
      (hsupp.trans Metric.ball_subset_closedBall)
  obtain ⟨D, hD0, hD⟩ := hcompact.exists_bound_iteratedFDeriv hψ 4
  refine ⟨D + 1, by linarith, ?_⟩
  intro z l hl
  let χ : Vec d → ℝ := fun x => ψ (l⁻¹ • (x - z))
  have hχ : ContDiff ℝ (⊤ : ℕ∞) χ := hψ.comp (by fun_prop)
  have hnorm (x : Vec d) : ‖l⁻¹ • (x - z)‖ = l⁻¹ * ‖x - z‖ := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hl.le)]
  have hs : tsupport χ ⊆ openCube z (β * l) := by
    have H := tsupport_comp_subset_preimage (f := fun x : Vec d => l⁻¹ • (x - z)) ψ (by fun_prop)
    intro x hx
    have hx' := hsupp (H hx)
    change l⁻¹ • (x - z) ∈ U at hx'
    rw [openCube_eq_supBall z (mul_pos hβ hl), Metric.mem_ball, dist_eq_norm]
    rw [Metric.mem_ball, dist_zero_right, hnorm] at hx'
    have he : l * (l⁻¹ * ‖x - z‖) = ‖x - z‖ := by field_simp
    calc
      ‖x - z‖ = l * (l⁻¹ * ‖x - z‖) := he.symm
      _ < l * (β / 2) := mul_lt_mul_of_pos_left hx' hl
      _ = β * l / 2 := by ring
  refine ⟨χ, ⟨hχ, ?_, hs⟩, ?_, fun x => h01 _, ⟨hχ, ?_⟩⟩
  · apply (isCompact_closedBall z (β * l / 2)).of_isClosed_subset isClosed_closure
    exact hs.trans ((openCube_eq_supBall z (mul_pos hβ hl)).symm ▸ Metric.ball_subset_closedBall)
  · intro x hx
    rw [openCube_eq_supBall z (mul_pos hα hl), Metric.mem_ball, dist_eq_norm] at hx
    apply hone
    change l⁻¹ • (x - z) ∈ Metric.closedBall 0 (α / 2)
    rw [Metric.mem_closedBall, dist_zero_right, hnorm]
    have h := mul_lt_mul_of_pos_left hx (inv_pos.mpr hl)
    have he : l⁻¹ * (α * l / 2) = α / 2 := by field_simp
    rw [he] at h
    exact h.le
  · intro n _ hn x
    have hdilate := iteratedFDeriv_comp_const_smul (l⁻¹) (hψ.of_le (by exact_mod_cast (le_top : (n : ℕ∞) ≤ ⊤)))
    have htranslate := iteratedFDeriv_comp_add_left (𝕜 := ℝ) (f := fun y : Vec d => ψ (l⁻¹ • y)) n (-z) x
    have hform : iteratedFDeriv ℝ n χ x = l⁻¹ ^ n • iteratedFDeriv ℝ n ψ (l⁻¹ • (x - z)) := by
      change iteratedFDeriv ℝ n (fun x => ψ (l⁻¹ • (x - z))) x = _
      simp only [hdilate] at htranslate
      convert htranslate using 2 <;> simp only [sub_eq_add_neg, add_comm]
    rw [hform, norm_smul, Real.norm_of_nonneg (pow_nonneg (inv_nonneg.mpr hl.le) _)]
    have he : l ^ n * (l⁻¹ ^ n * ‖iteratedFDeriv ℝ n ψ (l⁻¹ • (x - z))‖) =
        ‖iteratedFDeriv ℝ n ψ (l⁻¹ • (x - z))‖ := by
      rw [← mul_assoc, ← mul_pow, mul_inv_cancel₀ hl.ne', one_pow, one_mul]
    rw [he]
    exact (hD n hn _).trans (by linarith)

end
end SpontaneousStochasticity.Sharp.Heat
