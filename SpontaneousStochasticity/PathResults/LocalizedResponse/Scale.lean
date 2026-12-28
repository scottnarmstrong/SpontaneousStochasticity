module

public import SpontaneousStochasticity.PathResults.LocalizedResponse.Comparison
import SpontaneousStochasticity.Gauss.Parameters

/-! # Terminal cube, volume and logarithmic exponents -/

public section

open SpontaneousStochasticity
open Homogenization MarkovProcess MeasureTheory Set Gauss Viscous Sharp
open scoped ENNReal NNReal Topology
noncomputable section

namespace SpontaneousStochasticity.PathResults.LocalizedResponse

variable {d : ℕ}

variable {γ A c R l a K D V : ℝ} {t : ℝ≥0}

/-- The terminal scale has bounded heat time and physical time of order
the square root of the disorder. -/
theorem terminal_time (hg : 0 < γ ∧ γ ≤ 1/32) (hc : 0 < c)
    (hR : Interfaces.Gauss.isGaussianTimeScale (inviscidSpreadingLength hg hc t) 0) :
    1 ≤ inviscidSpreadingLength hg hc t ∧ inviscidSpreadingLength hg hc t < 3 ∧
    (t : ℝ) ≤ (9 / Real.sqrt c) * Real.sqrt γ := by
  have he := (gaussian_spreading_time_bounds hg hc t 0 hR).1
  change Real.sqrt (c / γ) * (t : ℝ) / 9 < (3 : ℝ) ^ ((2 - γ) * ((0 : ℤ) : ℝ)) at he
  simp only [Int.cast_zero,mul_zero,Real.rpow_zero,Real.sqrt_div hc.le] at he
  have hγ := hg.1
  refine ⟨by simpa using hR.1,by simpa using hR.2,?_⟩
  field_simp at he ⊢
  linarith

/-- Choose the triadic side in the prescribed half-open interval. -/
theorem terminal_cube (γ : ℝ) (hA : 1 ≤ A) (hr : 1 ≤ R) (hr' : R < 3)
    (hat : a*(t : ℝ) = R^2) (d : ℕ) :
    ∃ M : ℤ, diffusiveSide γ A a t M ∧ 1 ≤ (3 : ℝ)^M ∧
      ((3 : ℝ)^M)^d ≤ (81*A)^d * gaussianLogScale γ ^ ((d : ℝ)/2) := by
  let L := A * Real.sqrt (gaussianLogScale γ) * R
  have hs : 1 ≤ Real.sqrt (gaussianLogScale γ) :=
    Real.le_sqrt_of_sq_le (by simpa using gaussianLogScale_ge_one γ)
  have hL : 1 ≤ L := one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le hA hs) hr
  obtain ⟨m,hm,hm'⟩ := exists_mem_Ioc_zpow (zero_lt_one.trans_le hL)
    (by norm_num : (1 : ℝ) < 3)
  let M := m+1+2
  have h : (3 : ℝ)^(M-2) < 3*L := by
    unfold M
    rw [add_sub_cancel_right,zpow_add_one₀ (by norm_num),mul_comm]
    exact mul_lt_mul_of_pos_left hm (by norm_num)
  have hl : L ≤ (3 : ℝ)^(M-2) := by unfold M; rwa [add_sub_cancel_right]
  have he : (3 : ℝ)^M = 9*(3 : ℝ)^(M-2) := by
    rw [zpow_sub₀ (by norm_num)]
    norm_num
    ring
  refine ⟨M,?_,by linarith,?_⟩
  · unfold diffusiveSide
    rw [hat,Real.sqrt_sq (by linarith : 0 ≤ R)]
    exact ⟨hl,h⟩
  have hA' := zero_lt_one.trans_le hA
  have hu : (3 : ℝ)^M ≤ 81*A*Real.sqrt (gaussianLogScale γ) := by
    have hu := mul_le_mul_of_nonneg_left hr'.le
      (show 0 ≤ A * Real.sqrt (gaussianLogScale γ) by positivity)
    unfold L at h
    linarith
  refine (pow_le_pow_left₀ (by positivity) hu d).trans_eq ?_
  rw [mul_pow,Real.sqrt_eq_rpow,← Real.rpow_mul_natCast (gaussianLogScale_pos γ).le,
    show (1/2:ℝ)*d = (d:ℝ)/2 by ring]

/-- Constant for the sum of the two exit losses, the two quadratic errors
and the integrated first variation error. -/
@[expose] def totalCost (d : ℕ) (c A D K V : ℝ) : ℝ :=
  8 + (2*(81*A)^d*pairCost D K + K^2*V*(9/Real.sqrt c))

theorem totalCost_pos (d : ℕ) (hc : 0 < c) (hA : 1 ≤ A) (hV : 0 < V) :
    0 < totalCost d c A D K V := by
  have := zero_lt_one.trans_le hA
  unfold totalCost pairCost
  positivity

theorem error_sum (hg : 0 < γ ∧ γ ≤ 1/32) (hV : 0 < V)
    (ht : (t : ℝ) ≤ (9/Real.sqrt c) * Real.sqrt γ)
    (hl : l^d ≤ (81*A)^d * gaussianLogScale γ ^ ((d : ℝ)/2)) :
    let L := gaussianLogScale γ
    8*γ^4 + (2*(l^d * pairCost D K * (γ*L^9)) +
      K^2 * (V * Real.sqrt γ * L ^ (((d : ℝ)+11)/2)) * t) ≤
      totalCost d c A D K V * γ * L ^ (9+(d : ℝ)/2) := by
  intro L
  let p := 9 + (d : ℝ)/2
  have hL : 1 ≤ L := gaussianLogScale_ge_one γ
  have hL' := zero_lt_one.trans_le hL
  have hγ := hg.1
  have hx : γ^4 ≤ γ := by
    simpa using pow_le_pow_of_le_one hγ.le (by linarith [hg.2] : γ ≤ 1)
      (by decide : 1 ≤ (4 : ℕ))
  have h₀ : 8*γ^4 ≤ 8*γ*L^p :=
    (mul_le_mul_of_nonneg_left hx (by norm_num : (0 : ℝ) ≤ 8)).trans
      (le_mul_of_one_le_right (by positivity) (Real.one_le_rpow hL (by unfold p; positivity)))
  have hp : L^p = L^9 * L^((d : ℝ)/2) := by
    rw [show p = ((9 : ℕ) : ℝ)+(d : ℝ)/2 by unfold p; norm_num,
      Real.rpow_add hL',Real.rpow_natCast]
  have h₁ : 2*(l^d * pairCost D K * (γ*L^9)) ≤
      (2*(81*A)^d*pairCost D K)*γ*L^p := by
    have hn : 0 ≤ pairCost D K := by unfold pairCost; positivity
    calc
      _ ≤ 2*((81*A)^d * L^((d : ℝ)/2) * pairCost D K * (γ*L^9)) := by gcongr
      _ = _ := by rw [hp]; ring
  have h₂ : K^2 * (V * Real.sqrt γ * L ^ (((d : ℝ)+11)/2)) * t ≤
      (K^2*V*(9/Real.sqrt c))*γ*L^p := by
    calc
      _ ≤ K^2 * (V * Real.sqrt γ * L ^ p) * ((9/Real.sqrt c) * Real.sqrt γ) := by
        gcongr
        unfold p
        linarith
      _ = _ := by linear_combination K^2 * V * (9/Real.sqrt c) * L^p * Real.sq_sqrt hγ.le
  exact (add_le_add h₀ (add_le_add h₁ h₂)).trans_eq (by unfold totalCost p; ring)

end SpontaneousStochasticity.PathResults.LocalizedResponse

end
