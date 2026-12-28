module

public import SpontaneousStochasticity.Statements.Defs.PathLaw
public import Algsuperdiff.Section5.Support.VecGauge
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Topology.Order.LeftRightNhds
import Mathlib.Tactic.Linarith

/-! # Local Hölder regularity from a logarithmic modulus -/

public section

namespace SpontaneousStochasticity.PathModulus

open Algsuperdiff.Section5.Support Filter Homogenization Homogenization.Book.Ch02 MarkovProcess Set
open scoped NNReal Topology

private theorem pathModulus_log_absorption {a b alpha : ℝ} (hα : alpha < a) :
    ∃ ε > (0 : ℝ), ∀ δ ∈ Ioc (0 : ℝ) ε,
      δ ^ a * (Real.log (2 / δ)) ^ b ≤ ((1 : ℝ) / 2) ^ (alpha - a) * δ ^ alpha := by
  have he := (isLittleO_abs_log_rpow_rpow_nhdsGT_zero b (sub_neg.mpr hα)).bound
    (c := 1) zero_lt_one
  obtain ⟨ε, hε, h⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp he
  refine ⟨min 1 ε, lt_min zero_lt_one hε, ?_⟩
  intro δ hδ
  have hδε : δ ≤ ε := (le_min_iff.mp hδ.2).2
  have hδ₁ : δ ≤ 1 := (le_min_iff.mp hδ.2).1
  have hsmall := h (show δ / 2 ∈ Ioc (0 : ℝ) ε from
    ⟨by linarith only [hδ.1], by linarith only [hδε, hδ.1]⟩)
  have heq : |Real.log (δ / 2)| = Real.log (2 / δ) := by
    rw [abs_of_nonpos (Real.log_nonpos (by linarith only [hδ.1]) (by linarith only [hδ₁])),
      Real.log_div hδ.1.ne' (by norm_num), Real.log_div (by norm_num) hδ.1.ne']
    ring
  change ‖|Real.log (δ / 2)| ^ b‖ ≤ 1 * ‖(δ / 2) ^ (alpha - a)‖ at hsmall
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _), heq, one_mul,
    Real.norm_of_nonneg (Real.rpow_nonneg (div_nonneg hδ.1.le (by norm_num)) _)] at hsmall
  calc
    _ ≤ δ ^ a * (δ / 2) ^ (alpha - a) :=
      mul_le_mul_of_nonneg_left hsmall (Real.rpow_nonneg hδ.1.le _)
    _ = _ := by
      rw [show δ / 2 = (1 / 2) * δ by ring, Real.mul_rpow (by norm_num) hδ.1.le,
        mul_left_comm, ← Real.rpow_add hδ.1]
      congr 2
      ring

/-- A power-logarithmic modulus on the horizon gives a finite Euclidean
Hölder seminorm for every smaller positive exponent. -/
theorem pathModulus_holder_of_logarithmic {d : ℕ} (w : ContinuousPath (Vec d)) (T : ℝ≥0)
    {C a b alpha δ₀ : ℝ} (hC : 0 ≤ C) (hα₀ : 0 < alpha) (hα : alpha < a) (hδ₀ : 0 < δ₀)
    (hmod : ∀ δ ∈ Ioc (0 : ℝ) δ₀, ∀ s t : ℝ≥0, s < t → t ≤ T → (t : ℝ) - (s : ℝ) ≤ δ →
      vecNorm (w t - w s) ≤ C * δ ^ a * (Real.log (2 / δ)) ^ b) :
    ∃ H ≥ (0 : ℝ), ∀ s t : ℝ≥0, s ≤ t → t ≤ T →
      vecNorm (w t - w s) ≤ H * ((t : ℝ) - (s : ℝ)) ^ alpha := by
  obtain ⟨ε, hε, hb⟩ := pathModulus_log_absorption (b := b) hα
  let ρ := min ε δ₀
  have hρ : 0 < ρ := lt_min hε hδ₀
  obtain ⟨B, hB⟩ := (isCompact_Icc (a := (0 : ℝ≥0)) (b := T)).exists_bound_of_continuousOn
    w.continuous.continuousOn
  have hB₀ : 0 ≤ B := (norm_nonneg _).trans (hB 0 ⟨le_rfl, zero_le⟩)
  let H₁ := C * ((1 : ℝ) / 2) ^ (alpha - a)
  let H₂ := (2 * Real.sqrt d * B) / ρ ^ alpha
  have hH₁ : 0 ≤ H₁ := by dsimp [H₁]; positivity
  have hH₂ : 0 ≤ H₂ := by dsimp [H₂]; positivity
  refine ⟨max H₁ H₂, hH₁.trans (le_max_left _ _), ?_⟩
  intro s t hst ht
  rcases hst.eq_or_lt with rfl | hst'
  · simp [vecNorm, Real.zero_rpow hα₀.ne']
  let δ := (t : ℝ) - (s : ℝ)
  have hδ : 0 < δ := sub_pos.mpr (NNReal.coe_lt_coe.mpr hst')
  by_cases hsmall : δ ≤ ρ
  · have hsmall₁ : δ ≤ ε := hsmall.trans (min_le_left _ _)
    have hsmall₂ : δ ≤ δ₀ := hsmall.trans (min_le_right _ _)
    calc
      _ ≤ C * δ ^ a * (Real.log (2 / δ)) ^ b := hmod δ ⟨hδ, hsmall₂⟩ s t hst' ht le_rfl
      _ ≤ H₁ * δ ^ alpha := by
        dsimp [H₁]
        rw [mul_assoc, mul_assoc C]
        exact mul_le_mul_of_nonneg_left (hb δ ⟨hδ, hsmall₁⟩) hC
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hδ.le _)
  · have hbr : ρ ^ alpha ≤ δ ^ alpha :=
      Real.rpow_le_rpow hρ.le (le_of_not_ge hsmall) hα₀.le
    calc
      _ ≤ Real.sqrt d * ‖w t - w s‖ := vecNorm_le_sqrt_dim_mul_norm _
      _ ≤ 2 * Real.sqrt d * B := by
        have hn := norm_sub_le (w t) (w s)
        have hBT := hB t ⟨zero_le, ht⟩
        have hBS := hB s ⟨zero_le, hst'.le.trans ht⟩
        calc
          _ ≤ Real.sqrt d * (B + B) := by gcongr; linarith only [hn, hBT, hBS]
          _ = _ := by ring
      _ = H₂ * ρ ^ alpha := by dsimp [H₂]; field_simp [Real.rpow_pos_of_pos hρ alpha]
      _ ≤ _ := mul_le_mul (le_max_right _ _) hbr (Real.rpow_nonneg hρ.le _) (hH₂.trans (le_max_right _ _))

end SpontaneousStochasticity.PathModulus
