module

public import SpontaneousStochasticity.Deductions.Interior.MollifiedEquation
import SpontaneousStochasticity.Deductions.Interior.Smooth

/-! # The drift error tends uniformly to zero -/

public section

namespace SpontaneousStochasticity.Deductions.Interior

open Brown Filter Homogenization MeasureTheory Metric Set Yaglom
open scoped ENNReal NNReal Topology

variable {d : ℕ}

private theorem commutator_bound (h : SmoothStream d) (u : Vec d → ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (δ : Ioi (0 : ℝ)) n x {M : ℝ}, 0 ≤ M →
      (∀ y, dist y x ≤ radius δ n → ‖u y - u x‖ ≤ M) →
      ‖commutator (kernel δ n) h u x‖ ≤ M * C := by
  obtain ⟨L, hL⟩ := drift_lipschitz h
  choose B hB hI using fun i : Fin d => kernel_derivative_L1 i
  refine ⟨∑ i, (L : ℝ) * B i, Finset.sum_nonneg fun i _ => mul_nonneg L.coe_nonneg (hB i), ?_⟩
  intro δ n x M hM hosc
  let r := radius δ n
  let P (i : Fin d) (y : Vec d) := euclideanCoordDeriv i (kernel δ n) (x - y)
  have hr : 0 < r := radius_pos δ n
  have hterm (i : Fin d) :
      ‖∫ y, ((u y - u x) * (drift h y i - drift h x i)) * P i y‖ ≤
        M * ((L : ℝ) * B i) := by
    calc
      _ ≤ ∫ y, (M * ((L : ℝ) * r)) * ‖P i y‖ := by
        apply norm_integral_le_of_norm_le ((hI i δ n x).1.const_mul _)
        apply Eventually.of_forall
        intro y
        change ‖((u y - u x) * (drift h y i - drift h x i)) * P i y‖ ≤
          (M * ((L : ℝ) * r)) * ‖P i y‖
        by_cases hy : P i y = 0
        · simp only [hy, mul_zero, norm_zero, le_refl]
        have hd : dist y x ≤ r := by
          have hs := tsupport_euclideanCoordDeriv_subset_tsupport i (kernel δ n)
            (subset_closure hy)
          rw [kernel_support, mem_closedBall_zero_iff] at hs
          simpa only [dist_eq_norm, norm_sub_rev y x] using hs
        have hb : ‖drift h y i - drift h x i‖ ≤ (L : ℝ) * r := by
          refine (norm_le_pi_norm (drift h y - drift h x) i).trans ?_
          rw [← dist_eq_norm]
          exact (hL.dist_le_mul y x).trans (mul_le_mul_of_nonneg_left hd L.coe_nonneg)
        rw [norm_mul, norm_mul]
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul (hosc y hd) hb (norm_nonneg _) hM) (norm_nonneg _)
      _ = _ := by
        rw [integral_const_mul, (hI i δ n x).2]
        change (M * ((L : ℝ) * r)) * (r⁻¹ * B i) = _
        rw [show (M * ((L : ℝ) * r)) * (r⁻¹ * B i) =
          M * ((L : ℝ) * (r * r⁻¹) * B i) by ring, mul_inv_cancel₀ hr.ne', mul_one]
  unfold commutator
  exact (norm_sum_le _ _).trans ((Finset.sum_le_sum fun i _ => hterm i).trans_eq
    (Finset.mul_sum _ _ _).symm)

/-- Uniform continuity of the zero extension gives a bounded error sequence
whose sup norm converges to zero on every inner cube. -/
theorem commutator_control (h : SmoothStream d) {u : Vec d → ℝ} (hu : Continuous u)
    (hc : HasCompactSupport u) (δ : Ioi (0 : ℝ)) :
    (∃ M : ℝ, 0 ≤ M ∧ ∀ n x, ‖commutator (kernel δ n) h u x‖ ≤ M) ∧
      ∀ ε > (0 : ℝ), ∀ᶠ n in atTop, ∀ x, ‖commutator (kernel δ n) h u x‖ < ε := by
  obtain ⟨C, hC, hbound⟩ := commutator_bound h u
  obtain ⟨M, hM⟩ := hc.exists_bound_of_continuous hu
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  refine ⟨⟨(2 * M) * C, by positivity, fun n x => hbound δ n x (by positivity) ?_⟩, ?_⟩
  · intro y _
    have ht := (norm_sub_le (u y) (u x)).trans (add_le_add (hM y) (hM x))
    rwa [two_mul]
  · intro ε hε
    let m := ε / (C + 1)
    have hm : 0 < m := div_pos hε (by positivity)
    obtain ⟨ρ, hρ, hρu⟩ :=
      Metric.uniformContinuous_iff.mp (hc.uniformContinuous_of_continuous hu) m hm
    filter_upwards [(tendsto_order.1 (radius_tendsto_zero δ)).2 ρ hρ] with n hn x
    refine (hbound δ n x hm.le (fun y hy => ?_)).trans_lt ?_
    · rw [← dist_eq_norm]
      exact (hρu (hy.trans_lt hn)).le
    · have he : m * (C + 1) = ε := div_mul_cancel₀ _ (by positivity)
      linarith only [he, hm]

end SpontaneousStochasticity.Deductions.Interior
