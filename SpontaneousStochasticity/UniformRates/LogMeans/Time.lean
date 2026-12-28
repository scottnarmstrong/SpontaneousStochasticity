module

public import SpontaneousStochasticity.UniformRates.Interfaces.Averages
import Mathlib.MeasureTheory.Integral.Average

/-! # Selecting a log time with controlled Hölder envelope -/

public section

namespace SpontaneousStochasticity.UniformRates.LogMeans

open Homogenization MeasureTheory Resolvent Set Pairing
open scoped ENNReal

variable {d : ℕ} [NeZero d] {γ : ℝ}

private theorem interval_estimate {F : ℝ → ℝ≥0∞} (hF : Measurable F)
    {s w : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (hw : 0 < w) (hw' : w ≤ 1) :
    ∃ t ∈ Icc (0 : ℝ) 1, |s - t| ≤ w ∧
      F t ≤ (∫⁻ u in Icc (0 : ℝ) 1, F u) / ENNReal.ofReal w := by
  let b := min s (1 - w)
  have hb : 0 ≤ b := le_min hs.1 (sub_nonneg.mpr hw')
  have he : b + w ≤ 1 := by linarith only [show b ≤ 1 - w from min_le_right _ _]
  have hs' : s ∈ Icc b (b + w) := by
    refine ⟨min_le_left _ _, ?_⟩
    rw [← sub_le_iff_le_add]
    exact le_min (sub_le_self _ hw.le) (by linarith only [hs.2])
  have hsub : Icc b (b + w) ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc hb he
  let μ := volume.restrict (Icc b (b + w))
  have hm : μ univ = ENNReal.ofReal w := by
    rw [Measure.restrict_apply_univ, Real.volume_Icc, add_sub_cancel_left]
  have hne : μ ≠ 0 := by
    rw [Ne, ← Measure.measure_univ_eq_zero, hm]
    exact (ENNReal.ofReal_pos.mpr hw).ne'
  have hn : μ (Icc b (b + w))ᶜ = 0 := by
    rw [Measure.restrict_apply measurableSet_Icc.compl, compl_inter_self, measure_empty]
  obtain ⟨t, ht, h⟩ := exists_notMem_null_le_laverage hne hF.aemeasurable hn
  have ht' := notMem_compl_iff.mp ht
  refine ⟨t, hsub ht', abs_sub_le_iff.mpr ⟨by linarith [hs'.2, ht'.1],
    by linarith [ht'.2, hs'.1]⟩, ?_⟩
  rw [laverage_eq, hm] at h
  exact h.trans (ENNReal.div_le_div_right (lintegral_mono_set hsub) _)

variable (hd : 2 ≤ d) (hg : 0 < γ ∧ γ ≤ (1 : ℝ) / 32)
    (a : Ioi (0 : ℝ)) (j : ShellSequence d)

/-- The constant one in the envelope gives a lower bound for its norm. -/
theorem one_le_average : 1 ≤ logAverage hd hg a j := by
  unfold logAverage
  rw [← ENNReal.one_rpow (1 / (8 * (d : ℝ)))]
  apply ENNReal.rpow_le_rpow _ (by positivity)
  have he : (∫⁻ _ in Icc (0 : ℝ) 1, (1 : ℝ≥0∞)) = 1 := by
    rw [setLIntegral_const, Real.volume_Icc, sub_zero, ENNReal.ofReal_one, one_mul]
  refine he.ge.trans (lintegral_mono fun t => ?_)
  exact one_le_pow₀ (le_add_right le_rfl)

private theorem nearby_aux (H : ℝ → ℝ≥0∞) (hH : Measurable H)
    (A : ℝ≥0∞) (he : A = (∫⁻ t in Icc (0 : ℝ) 1, H t ^ (8 * d : ℕ)) ^
      (1 / (8 * (d : ℝ)) : ℝ)) (hA : A ≠ ⊤)
    {s r : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (hr : 0 < r) (hr' : r ≤ 1) :
    ∃ t ∈ Icc (0 : ℝ) 1, |s - t| ≤ r ^ d ∧
      H t ≤ ENNReal.ofReal (A.toReal / r ^ (1 / 8 : ℝ)) := by
  obtain ⟨t, ht, hst, h⟩ := interval_estimate (hH.pow_const (8 * d : ℕ)) hs
    (pow_pos hr d) (pow_le_one₀ hr.le hr')
  refine ⟨t, ht, hst, ?_⟩
  have hd0 : (0 : ℝ) < d := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne d)
  have hp : 0 ≤ 1 / (8 * (d : ℝ)) := by positivity
  have hroot := ENNReal.rpow_le_rpow h hp
  have hpow : (1 / (8 * (d : ℝ))) = (((8 * d : ℕ) : ℝ))⁻¹ := by push_cast; ring
  rw [ENNReal.div_rpow_of_nonneg _ _ hp, ENNReal.ofReal_rpow_of_nonneg
    (pow_pos hr d).le hp, ← Real.rpow_natCast_mul hr.le,
    show (d : ℝ) * (1 / (8 * (d : ℝ))) = 1 / 8 by field_simp] at hroot
  rw [ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_toReal hA]
  rw [he]
  rw [hpow, ENNReal.pow_rpow_inv_natCast (n := 8 * d) (Nat.mul_ne_zero (by decide) (NeZero.ne d))] at hroot
  rw [hpow]
  exact hroot

omit [NeZero d] in
private theorem log_measurable {F : ShellSequence d × Ioi (0 : ℝ) → ℝ≥0∞}
    (hF : Measurable F) : Measurable (fun t => F (j, logViscosity a t)) := by
  have hc : Continuous (logViscosity a) := by
    unfold logViscosity
    exact Continuous.subtype_mk (by fun_prop (disch := norm_num)) _
  have hpair : Measurable (fun t : ℝ => (j, logViscosity a t)) :=
    measurable_const.prodMk hc.measurable
  exact hF.comp hpair

/-- Every time has a neighbour within r^d where the envelope is bounded
by its global L^(8d) norm divided by r^(1/8). This also covers both endpoints. -/
theorem nearby (hm : supremaMeasurableStmt) (hA : logAverage hd hg a j ≠ ⊤)
    {s r : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (hr : 0 < r) (hr' : r ≤ 1) :
    ∃ t ∈ Icc (0 : ℝ) 1, |s - t| ≤ r ^ d ∧
      holderEnvelope hd hg (logViscosity a t) j ≤
        ENNReal.ofReal ((logAverage hd hg a j).toReal / r ^ (1 / 8 : ℝ)) := by
  have hm' := log_measurable a j (hm d hd γ hg).2.1
  exact nearby_aux (d := d) (fun t => holderEnvelope hd hg (logViscosity a t) j)
    hm' (logAverage hd hg a j) rfl hA hs hr hr'

end SpontaneousStochasticity.UniformRates.LogMeans
