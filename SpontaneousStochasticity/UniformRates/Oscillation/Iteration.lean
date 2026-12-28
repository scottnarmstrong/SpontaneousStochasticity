module

public import SpontaneousStochasticity.UniformRates.Oscillation.Decay

/-! # From small volume to an almost everywhere bound -/

public section

namespace SpontaneousStochasticity.UniformRates.Oscillation

open Homogenization MeasureTheory Set
open scoped ENNReal

variable {d : ℕ}

open Filter Topology

theorem twice_pow (hd : 2 ≤ d) {a b : ℝ} (ha : 0 ≤ a) (h : 2*a ≤ b) :
    a^d + a^d ≤ b^d := by
  refine le_trans ?_ (pow_le_pow_left₀ (by positivity) h d)
  rw [mul_pow, ← two_mul]
  exact mul_le_mul_of_nonneg_right (le_self_pow₀ (by norm_num) (by omega)) (by positivity)

private theorem choose_threshold (d : ℕ) {K : ℝ} (hK : 0 < K) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1/16 ∧ 4096 * K * 16^(d-1) * ε < 1 := by
  let c := 4096 * K * 16^(d-1)
  have hc : 0 < c := by unfold c; positivity
  refine ⟨min (1/16) (1/2 / c), by positivity, min_le_left .., ?_⟩
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (min_le_right ..) hc.le)
    (by change c * (1/2 / c) < 1; field_simp; norm_num)

private theorem threshold_step (hd : 2 ≤ d) {K ε u : ℝ} (hε : 0 < ε)
    (hk : 4096 * K * 16^(d-1) * ε < 1) (hu : 0 < u) :
    4096 * K * 1 * (ε * u^4)^d < u^4 * (ε * (u/2)^4)^(d-1) := by
  have he : ε * u^4 = 16 * (ε * (u/2)^4) := by ring
  have hpow : (ε * u^4)^d = 16^(d-1) * (ε * (u/2)^4)^(d-1) * (ε * u^4) := by
    rw [← mul_pow, ← he, ← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ d)]
  rw [hpow]
  convert mul_lt_mul_of_pos_right hk
    (by positivity : 0 < u^4 * (ε * (u/2)^4)^(d-1)) using 1 <;> ring

private theorem null_tail (hd : 2 ≤ d) (x : Vec d) (w : Vec d → ℝ)
    {r R t ε : ℝ} (h : ∀ i : ℕ, mass x R w t ≤ (ε * ((1/2)^i)^4 * r)^d) :
    ∀ᵐ y ∂volume.restrict (openCube x R), w y ≤ t := by
  have ht := tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0 : ℝ) ≤ 1/2) (by norm_num)
  have hz : mass x R w t ≤ 0 := by
    have hlim := (((ht.pow 4).const_mul ε).mul_const r).pow d
    simpa [zero_pow (by omega : d ≠ 0)] using ge_of_tendsto hlim (Eventually.of_forall h)
  have hm := (measureReal_eq_zero_iff
    (measure_ne_top_of_subset inter_subset_left (cube_fin x R))).mp
      (le_antisymm hz measureReal_nonneg)
  rw [ae_restrict_iff' (cube_meas x R), ae_iff]
  simpa only [not_forall, not_le, exists_prop, ofPred_and, ofPred_mem_eq] using hm

/-- On successively smaller cubes, a halving of both gaps permits
a factor of sixteen decrease in the d-th root of the upper volume. -/
theorem clear_tail (hd : 2 ≤ d) {K ε : ℝ} (hK : 0 < K) (hε : 0 < ε)
    (he : ε ≤ 1/16) (hk : 4096 * K * 16^(d-1) * ε < 1)
    {x : Vec d} {w : Vec d → ℝ} {r R S H start D F : ℝ}
    (hr : 0 < r) (hS : r/4 ≤ S) (hSr : S ≤ r) (hR : S ≤ R)
    (hD : 0 < D) (hs : start ≤ H-D) (hf : F ≤ D)
    (h : LevelEstimate x w K R H start F)
    (h0 : mass x S w (H-D) ≤ (ε*r)^d) :
    ∀ᵐ y ∂volume.restrict (openCube x (r/8)), w y ≤ H-D/2 := by
  let U (u : ℝ) := S/2 + S*u/2
  let t (u : ℝ) := H - D/2 - D*u/2
  have hSp : 0 < S := by linarith
  have hU (u : ℝ) (hu : 0 ≤ u) (hu' : u ≤ 1) : r/8 ≤ U u ∧ U u ≤ S := by
    unfold U
    constructor <;> nlinarith
  have ht (u : ℝ) (hu : 0 ≤ u) (hu' : u ≤ 1) : H-D ≤ t u ∧ t u ≤ H-D/2 := by
    unfold t
    constructor <;> nlinarith
  have hseq (i : ℕ) : let u := (1/2 : ℝ)^i
      mass x (U u) w (t u) ≤ (ε*u^4*r)^d := by
    induction i with
    | zero =>
      simpa only [pow_zero, one_pow, mul_one, show U 1 = S by unfold U; ring,
        show t 1 = H-D by unfold t; ring] using h0
    | succ i ih =>
      let u := (1/2 : ℝ)^i
      obtain ⟨hu,hu'⟩ := half_power i
      have hv : u/2 ≤ 1 := by unfold u; linarith
      have hpu : 0 < u := hu
      have hnext := hU (u/2) (by positivity) hv
      have hprev := hU u hu.le hu'
      have hlevel := ht u hu.le hu'
      have hn : U (u/2) ≤ U u := by unfold U; nlinarith
      have hns : 0 < U (u/2) := by linarith [hnext.1]
      have hmass : mass x (U (u/2)) w (t u) ≤ (ε*r)^d := by
        exact (mass_mono x w hn le_rfl).trans (ih.trans (pow_le_pow_left₀
          (by positivity) (mul_le_mul_of_nonneg_right
            (mul_le_of_le_one_right hε.le (pow_le_one₀ hu.le hu')) hr.le) d))
      rw [pow_succ, ← div_eq_mul_one_div]
      refine volume_drop h hd hK hr hns (hprev.2.trans hR) (hs.trans hlevel.1)
        (by linarith [hlevel.1] : H ≤ t u + D) hf hD hpu
        (by positivity : 0 < ε*(u/2)^4) one_pos ?_ ?_ ?_ ih ?_
        (threshold_step hd hε hk hpu)
      · unfold t; linarith
      · unfold U; nlinarith
      · rw [le_sub_iff_add_le]
        refine le_trans (add_le_add ?_ hmass)
          (twice_pow hd (by positivity : 0 ≤ ε*r) (by nlinarith [hnext.1]))
        exact pow_le_pow_left₀ (by positivity)
          (mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hε.le
            (pow_le_one₀ (by positivity) hv)) hr.le) d
      · rw [one_mul]
        exact (sub_le_self _ (show 0 ≤ mass _ _ _ _ from measureReal_nonneg)).trans
          ((mass_le x hns w _).trans (pow_le_pow_left₀ hns.le (hnext.2.trans hSr) d))
  apply null_tail hd x w (ε := ε) (r := r)
  intro i
  obtain ⟨hi,hi'⟩ := half_power i
  exact (mass_mono x w (hU _ hi.le hi').1 (ht _ hi.le hi').2).trans (hseq i)

/-- The one-sided oscillation improvement with a fixed fractional gain. -/
theorem improvement (hd : 2 ≤ d) {K : ℝ} (hK : 0 < K) :
    ∃ c : ℝ, 0 < c ∧ c ≤ 1 ∧
    ∀ (x : Vec d) (w : Vec d → ℝ) (r R S H D F : ℝ),
      0 < r → r/4 ≤ S → r/16 ≤ R-S → R ≤ r → 0 < D →
      LevelEstimate x w K R H (H-D) F →
      (r/16)^d ≤ S^d - mass x S w (H-D) → F ≤ c*D →
      ∀ᵐ y ∂volume.restrict (openCube x (r/8)), w y ≤ H-c*D/2 := by
  obtain ⟨ε,hε,he,hk⟩ := choose_threshold d hK
  obtain ⟨N,hN⟩ := small_tail hd hK hε
  obtain ⟨hc,hc'⟩ := half_power N
  refine ⟨_,hc,hc',fun x w r R S H D F hr hS hg hR hD h hlo hf => ?_⟩
  have hSR : S ≤ R := by linarith
  have hv := hN x w r R S H D F hr (by linarith) (hSR.trans hR) hg hR hD h
    ((pow_le_pow_left₀ (by positivity) (by nlinarith : ε*r ≤ r/16) d).trans hlo)
    (by rwa [mul_comm])
  rw [mul_comm D] at hv
  exact clear_tail hd hK hε he hk hr hS (hSR.trans hR) hSR (by positivity)
    (sub_le_sub_left (mul_le_of_le_one_left hD.le hc') H) hf h hv

end SpontaneousStochasticity.UniformRates.Oscillation
