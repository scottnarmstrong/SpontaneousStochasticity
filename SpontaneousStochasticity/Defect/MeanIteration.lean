module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Topology.Order.MonotoneContinuity

/-! # Algebraic decay from the lagged mean-response recursion -/

public section

namespace SpontaneousStochasticity.Defect

open Filter
open scoped Topology

private theorem finiteCutoff_choose_rate {q c : ℝ} (hq : q < 1) (hc : 0 < c) (k : ℕ) :
    ∃ α : ℝ, 0 < α ∧ α ≤ 1 / 4 ∧ α ≤ c ∧ q * (3 : ℝ) ^ (α * (k : ℝ)) < 1 := by
  let f (α : ℝ) := q * (3 : ℝ) ^ (α * (k : ℝ))
  have hf : Continuous f :=
    continuous_const.mul ((Real.continuous_const_rpow (by norm_num)).comp
      (continuous_id.mul continuous_const))
  have h₀ : f 0 < 1 := by simpa [f] using hq
  have hO : IsOpen {α | f α < 1} := isOpen_lt hf continuous_const
  have hmem : {α | f α < 1} ∈ 𝓝 (0 : ℝ) := hO.mem_nhds h₀
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hmem
  let α := min (ε / 2) (min (1 / 4) c)
  have hα : 0 < α := lt_min (by positivity) (lt_min (by norm_num) hc)
  have hlt : α < ε := (min_le_left _ _).trans_lt (by linarith only [hε])
  have hm : α ∈ Metric.ball (0 : ℝ) ε := by
    rwa [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg hα.le]
  exact ⟨α, hα, (min_le_right _ _).trans (min_le_left _ _),
    (min_le_right _ _).trans (min_le_right _ _), hball hm⟩

private theorem exponential_forcing_le {c α : ℝ} (hc : 0 < c) (hα : α ≤ c) (n : ℕ) :
    Real.exp (-c * (3 : ℝ) ^ (c * (n : ℝ))) ≤ c⁻¹ * (3 : ℝ) ^ (-α * (n : ℝ)) := by
  let x := c * (3 : ℝ) ^ (c * (n : ℝ))
  have hx : 0 < x := by dsimp [x]; positivity
  have h0 : x ≤ Real.exp x := by linarith only [Real.add_one_le_exp x]
  have hi := inv_anti₀ hx h0
  rw [← Real.exp_neg, show x⁻¹ = c⁻¹ * (3 : ℝ) ^ (-(c * (n : ℝ))) by
    rw [show x = c * (3 : ℝ) ^ (c * (n : ℝ)) from rfl, mul_inv, Real.rpow_neg (by norm_num)]] at hi
  rw [show -c * (3 : ℝ) ^ (c * (n : ℝ)) = -x by unfold x; ring]
  exact hi.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le (by norm_num)
    (by linarith only [mul_le_mul_of_nonneg_right hα (Nat.cast_nonneg n)])) (inv_nonneg.mpr hc.le))

/-- The contraction at lag (k) with stretched-exponential forcing yields an
algebraic rate. -/
theorem finiteCutoff_iterate_mean_recursion {q c C : ℝ} (hq₀ : 0 ≤ q) (hq₁ : q < 1)
    (hc : 0 < c) (hC : 0 ≤ C) {k : ℕ} (hk : 0 < k) :
    ∃ α K : ℝ, 0 < α ∧ α ≤ 1 / 4 ∧ 0 < K ∧
      ∀ J : ℕ → ℝ, Antitone J → J 0 ≤ 1 →
        (∀ n, k + 1 ≤ n → J n ≤ q * J (n - k) +
          C * Real.exp (-c * (3 : ℝ) ^ (c * (n : ℝ)))) →
        ∀ n, J n ≤ K * (3 : ℝ) ^ (-α * (n : ℝ)) := by
  obtain ⟨α, hα, hα₁, hαc, hq⟩ := finiteCutoff_choose_rate hq₁ hc k
  let contraction := q * (3 : ℝ) ^ (α * (k : ℝ))
  have hmargin : 0 < 1 - contraction := sub_pos.mpr hq
  let K := (3 : ℝ) ^ (α * (k : ℝ)) + (C * c⁻¹) / (1 - contraction)
  have hK : 0 < K := by dsimp only [K]; positivity
  have hforcing : C * c⁻¹ ≤ (1 - contraction) * K := by
    have h := le_add_of_nonneg_left (a := (C * c⁻¹) / (1 - contraction))
      (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 3) (α * (k : ℝ)))
    have hh := (div_le_iff₀ hmargin).mp h
    simpa only [K, mul_comm K] using hh
  refine ⟨α, K, hα, hα₁, hK, fun J hJ h₀ hstep n => ?_⟩
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : k + 1 ≤ n
    · have hkn : k ≤ n := by omega
      have hlt : n - k < n := by omega
      have hpow : (3 : ℝ) ^ (-α * ((n - k : ℕ) : ℝ)) =
          (3 : ℝ) ^ (α * (k : ℝ)) * (3 : ℝ) ^ (-α * (n : ℝ)) := by
        rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 3), Nat.cast_sub hkn]
        congr 1
        ring
      let g := (3 : ℝ) ^ (-α * (n : ℝ))
      have hg : 0 ≤ g := by dsimp [g]; positivity
      have hs := mul_le_mul_of_nonneg_left (exponential_forcing_le hc hαc n) hC
      have hshift := mul_le_mul_of_nonneg_left (ih _ hlt) hq₀
      rw [hpow] at hshift
      calc
        J n ≤ q * J (n - k) + C * Real.exp (-c * (3 : ℝ) ^ (c * (n : ℝ))) := hstep n hn
        _ ≤ q * (K * ((3 : ℝ) ^ (α * (k : ℝ)) * g)) + C * (c⁻¹ * g) := add_le_add hshift hs
        _ = contraction * K * g + (C * c⁻¹) * g := by dsimp only [contraction]; ring
        _ ≤ contraction * K * g + ((1 - contraction) * K) * g :=
          add_le_add (le_refl _) (mul_le_mul_of_nonneg_right hforcing hg)
        _ = K * g := by ring
    · have hn' : (n : ℝ) ≤ (k : ℝ) := by exact_mod_cast (show n ≤ k by omega)
      have hK' : (3 : ℝ) ^ (α * (k : ℝ)) ≤ K := by
        dsimp only [K]
        exact le_add_of_nonneg_right (by positivity)
      calc
        J n ≤ 1 := (hJ (Nat.zero_le n)).trans h₀
        _ ≤ (3 : ℝ) ^ (α * (k : ℝ)) * (3 : ℝ) ^ (-α * (n : ℝ)) := by
          rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 3)]
          exact Real.one_le_rpow (by norm_num)
            (by linarith only [mul_le_mul_of_nonneg_left hn' hα.le])
        _ ≤ _ := mul_le_mul_of_nonneg_right hK' (by positivity)

end SpontaneousStochasticity.Defect
