module

public import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Finite excess descent and passage from cofinal initial scales -/

public section

namespace SpontaneousStochasticity.Deductions.Slopes

open Filter Finset
open scoped Topology

private theorem le_at_top_of_steps {f : ℕ → ℝ} {n L : ℕ} (hn : n ≤ L)
    (h : ∀ k < L, f k ≤ f (k + 1)) : f n ≤ f L :=
  Nat.decreasingInduction (motive := fun k _ => f k ≤ f L)
    (fun k hk ih => (h k hk).trans ih) le_rfl hn

private theorem geometric_difference (K : ℝ) {ρ : ℝ} (hρ : ρ < 1) (n : ℕ) :
    (K / (1 - ρ)) * ρ ^ n =
      (K / (1 - ρ)) * ρ ^ (n + 1) + K * ρ ^ n := by
  have he := div_mul_cancel₀ K (sub_ne_zero.mpr hρ.ne')
  calc
    _ = (K / (1 - ρ)) * ρ ^ (n + 1) + ((K / (1 - ρ)) * (1 - ρ)) * ρ ^ n := by
      rw [pow_succ]
      ring
    _ = _ := by rw [he]

/-- On a finite descent, the maximum slope is controlled by the slope
and excess at the starting scale. -/
theorem finite_slope_bound {E σ : ℕ → ℝ} {a ρ K : ℝ}
    (ha : 0 ≤ a) (hρ₀ : 0 ≤ ρ) (hρ : ρ < 1) (hK : 0 ≤ K)
    (hsmall : 4 * K * a / (1 - ρ) ≤ 1 / 2)
    (hE : ∀ n, 0 ≤ E n) (hσ : ∀ n, 0 ≤ σ n)
    (hstep : ∀ n, E n ≤ E (n + 1) / 2 + a * ρ ^ n * σ (n + 1))
    (hslope : ∀ n, σ n ≤ σ (n + 1) + K * (E n + E (n + 1)))
    {n L : ℕ} (hn : n ≤ L) :
    σ n ≤ 2 * (σ L + 3 * K * E L) := by
  classical
  let I := range (L + 1)
  have hI : I.Nonempty := ⟨0, mem_range.mpr (Nat.succ_pos L)⟩
  let B := I.sup' hI σ
  have hB (k : ℕ) (hk : k ≤ L) : σ k ≤ B :=
    le_sup' σ (mem_range.mpr (Nat.lt_succ_of_le hk))
  have hB₀ : 0 ≤ B := (hσ 0).trans (hB 0 (Nat.zero_le _))
  let D := 4 * K * a * B / (1 - ρ)
  have hD₀ : 0 ≤ D := div_nonneg (by positivity) (sub_pos.mpr hρ).le
  have hD : D ≤ B / 2 := by
    calc
      D = (4 * K * a / (1 - ρ)) * B := by dsimp only [D]; ring
      _ ≤ _ := (mul_le_mul_of_nonneg_right hsmall hB₀).trans_eq (by ring)
  let v (k : ℕ) := σ k + 3 * K * E k - D * ρ ^ k
  have hv (k : ℕ) (hk : k < L) : v k ≤ v (k + 1) := by
    have hforcing := mul_le_mul_of_nonneg_left (hB (k + 1) (Nat.succ_le_of_lt hk))
      (mul_nonneg ha (pow_nonneg hρ₀ k))
    have hEx := mul_le_mul_of_nonneg_left ((hstep k).trans (add_le_add_right hforcing _))
      (show 0 ≤ 4 * K by positivity)
    dsimp only [v]
    linarith only [hEx, hslope k, geometric_difference (4 * K * a * B) hρ k,
      show 4 * K * (E (k + 1) / 2 + a * ρ ^ k * B) =
        2 * (K * E (k + 1)) + (4 * K * a * B) * ρ ^ k by ring,
      show K * (E k + E (k + 1)) = K * E k + K * E (k + 1) by ring]
  have hmax : B ≤ σ L + 3 * K * E L + D := by
    apply sup'_le _ _ _
    intro k hk
    have h := le_at_top_of_steps (Nat.le_of_lt_succ (mem_range.mp hk)) hv
    have hp : D * ρ ^ k ≤ D := mul_le_of_le_one_right hD₀ (pow_le_one₀ hρ₀ hρ.le)
    dsimp only [v] at h
    linarith only [h, hp, mul_nonneg hD₀ (pow_nonneg hρ₀ L),
      mul_nonneg (show 0 ≤ 3 * K by positivity) (hE k)]
  linarith only [hB n hn, hmax, hD]

/-- Initial excess zero and initial slope one along a cofinal subsequence
suffice for slope control and excess decay at every index. -/
theorem excess_from_cofinal_scales {E σ : ℕ → ℝ} {a ρ K : ℝ} {N : ℕ → ℕ}
    (ha : 0 ≤ a) (hρ₀ : 0 ≤ ρ) (hρ : ρ < 1) (hK : 0 ≤ K)
    (hsmall : 4 * K * a / (1 - ρ) ≤ 1 / 2)
    (hE : ∀ n, 0 ≤ E n) (hσ : ∀ n, 0 ≤ σ n)
    (hN : Tendsto N atTop atTop)
    (hElim : Tendsto (E ∘ N) atTop (𝓝 0)) (hσlim : Tendsto (σ ∘ N) atTop (𝓝 1))
    (hstep : ∀ n, E n ≤ E (n + 1) / 2 + a * ρ ^ n * σ (n + 1))
    (hslope : ∀ n, σ n ≤ σ (n + 1) + K * (E n + E (n + 1))) :
    ∀ n, σ n ≤ 2 ∧ E n ≤ 4 * a * ρ ^ n := by
  have hσ₂ (n : ℕ) : σ n ≤ 2 := by
    have ht : Tendsto (fun j => 2 * (σ (N j) + 3 * K * E (N j))) atTop (𝓝 2) := by
      simpa only [mul_zero, add_zero, mul_one, Function.comp_apply] using
        (hσlim.add (hElim.const_mul (3 * K))).const_mul 2
    exact le_of_tendsto_of_tendsto tendsto_const_nhds ht (((tendsto_atTop.1 hN) n).mono fun j hj =>
      finite_slope_bound ha hρ₀ hρ hK hsmall hE hσ hstep hslope hj)
  let v (n : ℕ) := E n - 4 * a * ρ ^ n
  have hv (n : ℕ) : v n ≤ v (n + 1) / 2 := by
    have hf := mul_le_mul_of_nonneg_left (hσ₂ (n + 1)) (mul_nonneg ha (pow_nonneg hρ₀ n))
    have hp := mul_le_mul_of_nonneg_left hρ.le
      (show 0 ≤ 2 * a * ρ ^ n by positivity)
    dsimp only [v]
    rw [pow_succ]
    linarith only [hstep n, hf, hp,
      show 4 * a * (ρ ^ n * ρ) = 2 * (2 * a * ρ ^ n * ρ) by ring,
      show a * ρ ^ n * 2 = 2 * a * ρ ^ n by ring, mul_one (2 * a * ρ ^ n)]
  have hm : Monotone (fun n => max (v n) 0) := monotone_nat_of_le_succ fun n => by
    refine max_le ((hv n).trans ?_) (le_max_right _ _)
    rcases le_total (v (n + 1)) 0 with h | h
    · exact (div_nonpos_of_nonpos_of_nonneg h (by norm_num)).trans (le_max_right _ _)
    · exact (half_le_self h).trans (le_max_left _ _)
  have hvE (n : ℕ) : max (v n) 0 ≤ E n :=
    max_le (sub_le_self _ (by positivity)) (hE n)
  intro n
  refine ⟨hσ₂ n, sub_nonpos.mp ?_⟩
  exact le_of_tendsto_of_tendsto tendsto_const_nhds hElim (((tendsto_atTop.1 hN) n).mono fun j hj =>
    (le_max_left _ _).trans ((hm hj).trans (hvE (N j))))

end SpontaneousStochasticity.Deductions.Slopes
