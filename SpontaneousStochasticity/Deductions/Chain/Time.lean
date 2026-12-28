module

public import SpontaneousStochasticity.Deductions.Chain.Deterministic
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! # The prescribed time step and the exponential cost -/

@[expose] public section

namespace SpontaneousStochasticity.Deductions.Chain

open Homogenization MeasureTheory MarkovProcess Set
open SpontaneousStochasticity.Chain
open scoped NNReal ENNReal

noncomputable section

/-- The integer part of the diffusive time gives positive steps, each with
normalized duration between one and two. -/
theorem step_size (D : ℝ) (hD : 0 < D) (T : ℝ≥0) (hT : 1 ≤ D*T) :
    let N := ⌊D*(T : ℝ)⌋₊
    let s := D*T/N
    1 ≤ N ∧ (N : ℝ) ≤ D*T ∧ D*T/2 ≤ N ∧ s ∈ Icc (1 : ℝ) 2 ∧
      N • (s / D).toNNReal = T := by
  intro N s
  have ht : 0 ≤ D*(T : ℝ) := by positivity
  have hN : (N : ℝ) ≤ D*T := Nat.floor_le ht
  have hN' : D*(T : ℝ) < N + 1 := Nat.lt_floor_add_one _
  have hN₁ : 1 ≤ N := by
    by_contra! h
    have he : N = 0 := by omega
    rw [he, Nat.cast_zero, zero_add] at hN'
    linarith
  have hN₁' : (1 : ℝ) ≤ N := by exact_mod_cast hN₁
  have hs : s ∈ Icc (1 : ℝ) 2 := by
    change 1 ≤ D*(T : ℝ)/N ∧ D*(T : ℝ)/N ≤ 2
    exact ⟨(le_div_iff₀ (by positivity)).mpr (by simpa using hN),
      (div_le_iff₀ (by positivity)).mpr (by linarith only [hN', hN₁'])⟩
  refine ⟨hN₁, hN, by linarith only [hN', hN₁'], hs, ?_⟩
  apply NNReal.coe_injective
  rw [nsmul_eq_mul, NNReal.coe_mul, NNReal.coe_natCast,
    Real.coe_toNNReal _ (by positivity : 0 ≤ s/D)]
  dsimp only [s]
  field_simp

/-- The endpoint ball after N steps implies the directional tail event. -/
theorem endpoint {d : ℕ} (e : Vec d) (he : euclideanNorm e = 1)
    (D : ℝ) (T : ℝ≥0) (N : ℕ) (h : ℝ≥0) (hN₁ : 1 ≤ N)
    (hN₂ : D*T/2 ≤ (N : ℝ)) (hT : N • h = T) :
    occupancy e h N ⊆ {w | (3/64 : ℝ) * D*T ≤ vecDot e (w T)} := by
  intro w hw
  have h := (mem_iInter.mp (mem_iInter.mp hw N)) le_rfl
  rw [hT] at h
  have hp := projection e he N (w T) h
  have hn : (1 : ℝ) ≤ N := by exact_mod_cast hN₁
  change (3/64 : ℝ) * D*T ≤ _
  linarith only [hp, hn, hN₂]

/-- The product of prefix and crossing probabilities is bounded below by the
claimed exponential in the normalized time. -/
theorem crossing_cost (p : ℝ) (hp : p ∈ Ioo (0 : ℝ) 1) (u : ℝ) (N : ℕ)
    (hN : (N : ℝ) ≤ u) :
    ENNReal.ofReal (Real.exp (-(1 - Real.log p) * u)) ≤
      ENNReal.ofReal (Real.exp (-(N : ℝ))) * ENNReal.ofReal p ^ N := by
  rw [← ENNReal.ofReal_pow hp.1.le, ← ENNReal.ofReal_mul (Real.exp_pos _).le]
  apply ENNReal.ofReal_le_ofReal
  rw [show p^N = Real.exp ((N : ℝ) * Real.log p) by rw [Real.exp_nat_mul, Real.exp_log hp.1],
    ← Real.exp_add, Real.exp_le_exp]
  have hlog := Real.log_neg hp.1 hp.2
  nlinarith only [mul_le_mul_of_nonneg_left hN (show 0 ≤ 1 - Real.log p by linarith)]

end
end SpontaneousStochasticity.Deductions.Chain
