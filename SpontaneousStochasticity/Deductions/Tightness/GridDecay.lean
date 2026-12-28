module

public import SpontaneousStochasticity.PathResults.Interfaces.Events
import Mathlib.Analysis.SpecificLimits.Normed

/-! # Decay of the probability bound on the common exit grid -/

public section

namespace SpontaneousStochasticity.Deductions.Tightness

open Filter MeasureTheory PathResults Set
open Interfaces.Gridselect Interfaces.Tight
open scoped ENNReal NNReal Topology

/-- The least admissible scale gap has a triadic factor growing at most
linearly in the grid level. -/
theorem gap_linear {d : ℕ} {c : ℝ} (hc : 0 < c) {k : ℕ → ℕ}
    (hk : ∀ N : ℕ, 1 ≤ N → isLimitGridGap d c N (k N)) :
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 1 ≤ N → (3 : ℝ) ^ k N ≤ C * N := by
  let C : ℝ := (3 : ℝ) ^ (d + 3) + 3 * (8 * d / c)
  refine ⟨C, by dsimp [C]; positivity, fun N hN => ?_⟩
  obtain ⟨⟨hdk, _⟩, hmin⟩ := hk N hN
  have hn : (1 : ℝ) ≤ N := by exact_mod_cast hN
  by_cases he : k N = d + 3
  · rw [he]
    calc
      _ ≤ (3 : ℝ) ^ (d + 3) * N := le_mul_of_one_le_right (by positivity) hn
      _ ≤ C * N := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        dsimp [C]
        linarith [show 0 ≤ 3 * (8 * (d : ℝ) / c) by positivity]
  · have hprev : ¬ (8 * d * (N : ℝ)) / c ≤ (3 : ℝ) ^ (k N - 1) := by
      intro h
      have hcontra := hmin (show k N - 1 ∈ _ from ⟨by omega, by simpa using h⟩)
      omega
    calc
      (3 : ℝ) ^ k N = (3 : ℝ) ^ (k N - 1) * 3 := by
        rw [← pow_succ, show k N - 1 + 1 = k N by omega]
      _ ≤ (8 * d * (N : ℝ) / c) * 3 :=
        mul_le_mul_of_nonneg_right (lt_of_not_ge hprev).le (by norm_num)
      _ = (3 * (8 * d / c)) * N := by ring
      _ ≤ C * N := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        dsimp [C]
        linarith [show 0 ≤ (3 : ℝ) ^ (d + 3) by positivity]

/-- The time mesh is strictly positive. -/
theorem mesh_pos (γ : ℝ) {c : ℝ} (hc : 0 < c) (N q : ℕ) :
    0 < gridTime γ c N q := by
  unfold gridTime tightnessDiscount
  positivity

/-- The reciprocal time mesh separates into the spatial scale and the scale
gap with their respective exponents. -/
theorem mesh_inv (γ : ℝ) {c : ℝ} (hc : 0 < c) (N q : ℕ) :
    (gridTime γ c N q)⁻¹ =
      (4 / c) * (3 : ℝ) ^ ((2 - γ) * ((N : ℝ) + 1)) *
        ((3 : ℝ) ^ q) ^ (1 - γ) := by
  unfold gridTime tightnessDiscount
  rw [inv_div]
  push_cast
  rw [show -(2 - γ) * (-(N : ℝ) - q - 1) =
      (2 - γ) * ((N : ℝ) + 1) + (q : ℝ) * (1 - γ) + q by ring,
    Real.rpow_add (by norm_num : (0 : ℝ) < 3),
    Real.rpow_add (by norm_num : (0 : ℝ) < 3),
    Real.rpow_natCast, ← Real.rpow_natCast_mul (by norm_num : (0 : ℝ) ≤ 3)]
  field_simp

/-- The reciprocal time mesh is bounded by the polynomial factor
of degree one minus the scaling exponent times the prescribed geometric factor. -/
theorem mesh_count {d : ℕ} {γ c : ℝ} (hg : 0 ≤ γ ∧ γ ≤ 1) (hc : 0 < c)
    {k : ℕ → ℕ} (hk : ∀ N : ℕ, 1 ≤ N → isLimitGridGap d c N (k N)) :
    ∃ D : ℝ, 0 < D ∧ ∀ N : ℕ, 1 ≤ N →
      (gridTime γ c N (k N))⁻¹ ≤
        D * (N : ℝ) ^ (1 - γ) * (3 : ℝ) ^ ((2 - γ) * N) := by
  obtain ⟨C, hC, hbound⟩ := gap_linear hc hk
  let D := (4 / c) * (3 : ℝ) ^ (2 - γ) * C ^ (1 - γ)
  refine ⟨D, by dsimp [D]; positivity, fun N hN => ?_⟩
  have hb : ((3 : ℝ) ^ k N) ^ (1 - γ) ≤ (C * N) ^ (1 - γ) :=
    Real.rpow_le_rpow (by positivity) (hbound N hN) (sub_nonneg.mpr hg.2)
  rw [mesh_inv γ hc, show (2 - γ) * ((N : ℝ) + 1) = (2 - γ) + (2 - γ) * N by ring,
    Real.rpow_add (by norm_num : (0 : ℝ) < 3)]
  calc
    _ ≤ (4 / c) * ((3 : ℝ) ^ (2 - γ) * (3 : ℝ) ^ ((2 - γ) * N)) *
        (C * N) ^ (1 - γ) := by gcongr
    _ = _ := by
      rw [Real.mul_rpow hC.le (Nat.cast_nonneg N)]
      dsimp [D]
      ring

/-- The reciprocal mesh grows at most as a polynomial of degree one times
the geometric factor (9^N), by the scale-gap estimate. -/
theorem mesh_inv_bound {d : ℕ} {γ c : ℝ} (hg : 0 ≤ γ ∧ γ ≤ 1) (hc : 0 < c)
    {k : ℕ → ℕ} (hk : ∀ N : ℕ, 1 ≤ N → isLimitGridGap d c N (k N)) :
    ∃ D : ℝ, 0 < D ∧ ∀ N : ℕ, 1 ≤ N →
      (gridTime γ c N (k N))⁻¹ ≤ D * N * (9 : ℝ) ^ N := by
  obtain ⟨D, hD, hbound⟩ := mesh_count hg hc hk
  refine ⟨D, hD, fun N hN => (hbound N hN).trans ?_⟩
  have hn : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have ha : (N : ℝ) ^ (1 - γ) ≤ N := by
    simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_le hn (show 1 - γ ≤ 1 by linarith [hg.1])
  have hb : (3 : ℝ) ^ ((2 - γ) * N) ≤ (9 : ℝ) ^ N := by
    calc
      _ ≤ (3 : ℝ) ^ (2 * (N : ℝ)) := by
        apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
        nlinarith [hg.1, show 0 ≤ (N : ℝ) by positivity]
      _ = _ := by rw [Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3)]; norm_num [Real.rpow_natCast]
  gcongr

/-- The failure probability in Lemma 7.13 vanishes as the grid level tends
to infinity. -/
theorem grid_error_tendsto_zero {d : ℕ} (hd : 2 ≤ d) {γ c : ℝ}
    (hg : 0 < γ ∧ γ ≤ 1 / 32) (hc : 0 < c) {k : ℕ → ℕ}
    (hk : ∀ N : ℕ, 1 ≤ N → isLimitGridGap d c N (k N)) (T : ℝ≥0) :
    Tendsto (fun N : ℕ => ENNReal.ofReal
      ((2 + (T : ℝ) / gridTime γ c N (k N)) * Real.exp (-4 * d * (N : ℝ)))) atTop (𝓝 0) := by
  obtain ⟨D, hD, hbound⟩ := mesh_inv_bound ⟨hg.1.le, by linarith [hg.2]⟩ hc hk
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have he : 9 * Real.exp (-4 * d) < 1 := by
    have h := Real.add_one_lt_exp (show (4 * (d : ℝ)) ≠ 0 by linarith)
    rw [show -4 * (d : ℝ) = -(4 * d) by ring, Real.exp_neg, ← div_eq_mul_inv]
    apply (div_lt_iff₀ (Real.exp_pos _)).mpr
    linarith
  have h₀ : Tendsto (fun N : ℕ => (2 : ℝ) * (Real.exp (-4 * d)) ^ N) atTop (𝓝 0) := by
    have hlt : Real.exp (-4 * d) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    simpa only [mul_zero] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (Real.exp_nonneg _) hlt).const_mul 2
  have h₁ : Tendsto (fun N : ℕ => (T : ℝ) * D * ((N : ℝ) * (9 * Real.exp (-4 * d)) ^ N))
      atTop (𝓝 0) := by
    simpa only [mul_zero, pow_one] using
      (tendsto_pow_const_mul_const_pow_of_lt_one 1 (by positivity) he).const_mul ((T : ℝ) * D)
  have hlim : Tendsto (fun N : ℕ => (2 : ℝ) * (Real.exp (-4 * d)) ^ N +
      (T : ℝ) * D * ((N : ℝ) * (9 * Real.exp (-4 * d)) ^ N)) atTop (𝓝 0) := by
    simpa only [zero_add] using h₀.add h₁
  rw [← ENNReal.ofReal_zero]
  apply ENNReal.tendsto_ofReal
  apply squeeze_zero' _ _ hlim
  · exact Eventually.of_forall fun N => by unfold gridTime tightnessDiscount; positivity
  · filter_upwards [eventually_ge_atTop 1] with N hN
    rw [div_eq_mul_inv]
    calc
      _ ≤ (2 + (T : ℝ) * (D * N * (9 : ℝ) ^ N)) * Real.exp (-4 * d * (N : ℝ)) := by
        gcongr
        exact hbound N hN
      _ = _ := by
        rw [mul_comm (-4 * (d : ℝ)) (N : ℝ), Real.exp_nat_mul, mul_pow]
        ring

/-- The diameter of the small grid cubes tends to zero. -/
theorem grid_diameter_tendsto_zero (d : ℕ) :
    Tendsto (fun N : ℕ => Real.sqrt d * (3 : ℝ) ^ (-(N : ℤ))) atTop (𝓝 0) := by
  simpa only [zpow_neg, zpow_natCast, ← inv_pow, mul_zero] using
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : 0 ≤ (3 : ℝ)⁻¹)
      (by norm_num : (3 : ℝ)⁻¹ < 1)).const_mul (Real.sqrt d)

end SpontaneousStochasticity.Deductions.Tightness
