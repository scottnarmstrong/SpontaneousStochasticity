module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Choosing the group scales, block widths and disorder threshold -/

public section

namespace SpontaneousStochasticity.BlockExpansion.FourthMoment

open Filter Topology

private theorem decay {t : ℝ} (ht : 0 < t) (n : ℤ) :
    ∃ j : ℤ, n ≤ j ∧ ∀ h : ℤ, j ≤ h → (3 : ℝ) ^ (-(h : ℝ) / 2) ≤ t := by
  have he : Tendsto (fun h : ℤ => -(h : ℝ) / 2) atTop atBot :=
    (tendsto_neg_atTop_atBot.comp tendsto_intCast_atTop_atTop).atBot_div_const (by norm_num)
  have he' : Tendsto (fun h : ℤ => (3 : ℝ) ^ (-(h : ℝ) / 2)) atTop (𝓝 0) :=
    (tendsto_rpow_atBot_of_base_gt_one 3 (by norm_num)).comp he
  obtain ⟨j, hj⟩ := eventually_atTop.1 (he'.eventually (ge_mem_nhds ht))
  exact ⟨max n j, le_max_left _ _, fun h hh => hj h ((le_max_right _ _).trans hh)⟩

private theorem decay_dim {d : ℕ} (hd : 2 ≤ d) {h : ℤ} (hh : 0 ≤ h) :
    (3 : ℝ) ^ (-(d : ℝ) * h / 2) ≤ (3 : ℝ) ^ (-(h : ℝ) / 2) := by
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast (show 1 ≤ d by omega)
  have hh' : (0 : ℝ) ≤ h := by exact_mod_cast hh
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  linarith only [mul_le_mul_of_nonneg_right hd' hh']

/-- The two group scales can be taken equal. They are fixed using only
the constant independent of the group scales. -/
theorem choose_groups {d : ℕ} (hd : 2 ≤ d) {C : ℝ} (hc : 0 < C) :
    ∃ k : ℤ, 2 ≤ k ∧ C ^ 4 * ((3 : ℝ) ^ (-(d : ℝ) * k / 2) + (3 : ℝ) ^ (-k)) ≤
      (1 / 16 : ℝ) ^ 4 / 2 := by
  let t := (1 / 16 : ℝ) ^ 4 / 4 / C ^ 4
  obtain ⟨k, hk, hkt⟩ := decay (show 0 < t by unfold t; positivity) 2
  have hu := (decay_dim hd (show 0 ≤ k by omega)).trans (hkt k le_rfl)
  have hv : (3 : ℝ) ^ (-k) ≤ t := by
    refine le_trans ?_ (hkt k le_rfl)
    rw [← Real.rpow_intCast, Int.cast_neg]
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    have hk' : (2 : ℝ) ≤ k := by exact_mod_cast hk
    linarith
  refine ⟨k, hk, ?_⟩
  have h1 := (le_div_iff₀' (by positivity : 0 < C ^ 4)).mp hu
  have h2 := (le_div_iff₀' (by positivity : 0 < C ^ 4)).mp hv
  linarith only [h1, h2]

/-- After the group scales have fixed the second constant, choose a
lower width and a disorder threshold valid for all larger widths. -/
theorem choose_width {d : ℕ} (hd : 2 ≤ d) {C F B : ℝ} (hc : 0 < C) (hf : F ≤ C)
    (hb : 0 < B) {k : ℤ} (hk : 2 ≤ k)
    (hgroup : C ^ 4 * ((3 : ℝ) ^ (-(d : ℝ) * k / 2) + (3 : ℝ) ^ (-k)) ≤
      (1 / 16 : ℝ) ^ 4 / 2) :
    ∃ (h₀ : ℤ) (g : ℝ), k+k+2 ≤ h₀ ∧ 0 < g ∧
      ∀ (h : ℤ), h₀ ≤ h → ∀ γ : ℝ, γ ≤ g →
        C ^ 3 * (F * ((3 : ℝ) ^ (-(d : ℝ) * k / 2) + (3 : ℝ) ^ (-k)) +
          B * (Real.sqrt γ + (3 : ℝ) ^ (-(h : ℝ) / 2))) ≤ (1 / 16 : ℝ) ^ 4 ∧
        C * ((3 : ℝ) ^ (-(d : ℝ) * h / 2) + Real.sqrt γ) ≤ 1 / 16 := by
  let t := min ((1 / 16 : ℝ) ^ 4 / 4 / (C ^ 3 * B)) (1 / 32 / C)
  have ht : 0 < t := by unfold t; positivity
  obtain ⟨h₀, hh₀, hdec⟩ := decay ht (k+k+2)
  refine ⟨h₀, t ^ 2, hh₀, by positivity, ?_⟩
  intro h hh γ hg
  have hg' := Real.sqrt_le_iff.mpr ⟨ht.le, hg⟩
  have h1 := (le_div_iff₀' (by positivity : 0 < C ^ 3 * B)).mp
    (hg'.trans (min_le_left _ _))
  have h2 := (le_div_iff₀' (by positivity : 0 < C ^ 3 * B)).mp
    ((hdec h hh).trans (min_le_left _ _))
  constructor
  · have h3 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hf
      (show 0 ≤ (3 : ℝ) ^ (-(d : ℝ) * k / 2) + (3 : ℝ) ^ (-k) by positivity))
      (show 0 ≤ C ^ 3 by positivity)
    linarith only [h1, h2, h3, hgroup]
  · have h4 := (le_div_iff₀' hc).mp (hg'.trans (min_le_right _ _))
    have h5 := (le_div_iff₀' hc).mp
      ((decay_dim hd (show 0 ≤ h by omega)).trans ((hdec h hh).trans (min_le_right _ _)))
    linarith only [h4, h5]

end SpontaneousStochasticity.BlockExpansion.FourthMoment
