module

public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! # Powers of the disorder and its logarithm -/

public section

namespace SpontaneousStochasticity.Gauss

open Filter Set
open scoped Topology

/-- The logarithmic factor `1 + |log γ|`. -/
@[expose] noncomputable def gaussianLogScale (gamma : ℝ) : ℝ :=
  1 + |Real.log gamma|

theorem gaussianLogScale_ge_one (gamma : ℝ) : 1 ≤ gaussianLogScale gamma :=
  le_add_of_nonneg_right (abs_nonneg _)

theorem gaussianLogScale_pos (gamma : ℝ) : 0 < gaussianLogScale gamma :=
  zero_lt_one.trans_le (gaussianLogScale_ge_one gamma)

theorem gaussian_logScale_tendsto_atTop :
    Tendsto gaussianLogScale (𝓝[>] (0 : ℝ)) atTop :=
  tendsto_atTop_mono (fun g => le_add_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 1))
    (tendsto_abs_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero)

theorem gaussian_eventually_logScale_le :
    ∀ᶠ g : ℝ in 𝓝[>] 0, gaussianLogScale g ≤ 2 * |Real.log g| := by
  filter_upwards [(tendsto_abs_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero).eventually_ge_atTop 1]
    with g hg
  exact (add_le_add hg le_rfl).trans_eq (two_mul _).symm

theorem gaussian_rpow_logScale_tendsto_zero {a b : ℝ} (ha : 0 < a) (hb : 0 ≤ b) :
    Tendsto (fun g : ℝ => g ^ a * gaussianLogScale g ^ b) (𝓝[>] 0) (𝓝 0) := by
  have ht := (isLittleO_abs_log_rpow_rpow_nhdsGT_zero b (neg_lt_zero.mpr ha)).tendsto_div_nhds_zero
  have hRat : Tendsto (fun g : ℝ => g ^ a * |Real.log g| ^ b) (𝓝[>] 0) (𝓝 0) := by
    refine ht.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with g hg
    rw [Real.rpow_neg (le_of_lt (show 0 < g from hg)), div_inv_eq_mul, mul_comm]
  apply squeeze_zero' _ _ (by simpa only [mul_zero] using hRat.const_mul ((2 : ℝ) ^ b))
  · filter_upwards [self_mem_nhdsWithin] with g hg
    exact mul_nonneg (Real.rpow_nonneg (le_of_lt (show 0 < g from hg)) _)
      (Real.rpow_nonneg (gaussianLogScale_pos g).le _)
  · filter_upwards [self_mem_nhdsWithin, gaussian_eventually_logScale_le] with g hg hlog
    have hh := Real.rpow_le_rpow (gaussianLogScale_pos g).le hlog hb
    rw [Real.mul_rpow (by norm_num) (abs_nonneg _)] at hh
    exact (mul_le_mul_of_nonneg_left hh
      (Real.rpow_nonneg (le_of_lt (show 0 < g from hg)) _)).trans_eq (mul_left_comm _ _ _)

/-- Turn an eventual small-disorder statement into a threshold of the form
used by the interfaces. -/
theorem gaussian_exists_gamma_threshold {q : ℝ → Prop} (hq : ∀ᶠ g in 𝓝[>] 0, q g) :
    ∃ gamma0 : ℝ, 0 < gamma0 ∧ gamma0 ≤ 1 / 32 ∧ ∀ g : ℝ, 0 < g → g ≤ gamma0 → q g := by
  obtain ⟨g0, hg0, hsub⟩ := mem_nhdsGT_iff_exists_Ioc_subset.1 hq
  refine ⟨min g0 (1 / 32), lt_min hg0 (by norm_num), min_le_right _ _, ?_⟩
  intro g hpos hsmall
  exact hsub ⟨hpos, hsmall.trans (min_le_left _ _)⟩

/-- The moment order chosen for the Gaussian event. -/
@[expose] noncomputable def gaussianMomentOrder (gamma : ℝ) : ℝ :=
  gamma ^ (-(1 : ℝ) / 3) * gaussianLogScale gamma ^ (-7 : ℝ)

theorem gaussianMomentOrder_pos {gamma : ℝ} (hg : 0 < gamma) : 0 < gaussianMomentOrder gamma :=
  mul_pos (Real.rpow_pos_of_pos hg _) (Real.rpow_pos_of_pos (gaussianLogScale_pos gamma) _)

theorem gaussianMomentOrder_tendsto_atTop :
    Tendsto gaussianMomentOrder (𝓝[>] (0 : ℝ)) atTop := by
  have h0 := gaussian_rpow_logScale_tendsto_zero (a := 1 / 3) (b := 7) (by norm_num) (by norm_num)
  have he : Tendsto (fun g : ℝ => g ^ (1 / 3 : ℝ) * gaussianLogScale g ^ (7 : ℝ))
      (𝓝[>] 0) (𝓝[>] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ h0 <| by
      filter_upwards [self_mem_nhdsWithin] with g hg
      exact mul_pos (Real.rpow_pos_of_pos (show 0 < g from hg) _)
        (Real.rpow_pos_of_pos (gaussianLogScale_pos g) _)
  refine (tendsto_inv_nhdsGT_zero.comp he).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with g hg
  change (g ^ (1 / 3 : ℝ) * gaussianLogScale g ^ (7 : ℝ))⁻¹ = gaussianMomentOrder g
  change 0 < g at hg
  unfold gaussianMomentOrder
  rw [mul_inv, show -(1 : ℝ) / 3 = -(1 / 3) by ring, Real.rpow_neg hg.le,
    Real.rpow_neg (gaussianLogScale_pos g).le]

end SpontaneousStochasticity.Gauss
