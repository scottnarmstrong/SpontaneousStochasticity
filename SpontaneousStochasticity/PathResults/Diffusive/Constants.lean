module

public import SpontaneousStochasticity.PathResults.Interfaces.Cubes

/-! # Common constants for the Green and exit estimates -/

public section

namespace SpontaneousStochasticity.PathResults.Diffusive

open Homogenization MarkovProcess MeasureTheory Set Gauss Viscous
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section5.Support
open scoped ENNReal NNReal

noncomputable section

variable {d : ℕ} {γ cstar : ℝ} {P : ProbabilityMeasure (ShellSequence d)}

variable {B D b c : ℝ} {hd : 2 ≤ d} {hg : 0 < γ ∧ γ ≤ 1/32}
  {hP : ShellLaw d γ cstar P} {p : ExitParameters}

/-- Increasing the moment constant also restricts the interval of orders. -/
theorem amplitude_mono {E : ShellSequence d → ℝ} (h : amplitude P γ D E)
    (hγ : 0 < γ) (hD : 0 < D) (hDB : D ≤ B) : amplitude P γ B E := by
  refine ⟨h.1, h.2.1, fun q hq hq' => ?_⟩
  have hi := (inv_le_inv₀ (hD.trans_le hDB) hD).mpr hDB
  refine (h.2.2 q hq (hq'.trans ?_)).trans (ENNReal.ofReal_le_ofReal ?_)
  · gcongr
  · gcongr

/-- The operator estimate remains valid with a larger constant on the same event. -/
theorem green_mono {E : ShellSequence d → ℝ} {ν : Ioi (0 : ℝ)} {n : ℤ}
    (h : greenEstimates hg hP ν n D E) (he : ∀ j, 0 ≤ E j) (hDB : D ≤ B) :
    greenEstimates hg hP ν n B E := by
  intro z neg
  refine ⟨(h z neg).1, ?_⟩
  filter_upwards [(h z neg).2] with j hj
  obtain ⟨hj, hl, hG⟩ := hj
  refine ⟨hj, hl, fun a ha => ?_⟩
  obtain ⟨G, hG, hb⟩ := hG a ha
  refine ⟨G, hG, hb.trans (ENNReal.ofReal_le_ofReal ?_)⟩
  have hs : 0 < (effectiveDiffusivity P hP n ν : ℝ) := (effectiveDiffusivity P hP n ν).2
  have := he (signedShift z neg j)
  gcongr

/-- Decreasing the Laplace rate and increasing the depth and time constant
preserves the estimates of Proposition 3.10 for the original depth. -/
theorem exit_mono (h : exitEstimates hd hg hP p c D) (hcs : 0 < cstar)
    (hD : 0 < D) (hbc : b ≤ c) (hDB : D ≤ B) : exitEstimates hd hg hP p b B := by
  intro ν m Y
  obtain ⟨hm, hy, ht, htail, hex⟩ := h ν m
  have hγ := hg.1
  have hi := (inv_le_inv₀ (hD.trans_le hDB) hD).mpr hDB
  refine ⟨hm, hy, ht, ?_, ?_⟩
  · intro z k hk
    refine (htail z k hk).trans (ENNReal.ofReal_le_ofReal ?_)
    gcongr
  intro z j y hj neg L K hK τ
  obtain ⟨hl, hp⟩ := hex z j y hj neg L K hK
  constructor
  · intro n hn hn' T x hx
    refine (hl n hn hn' x hx).trans (ENNReal.ofReal_le_ofReal ?_)
    gcongr
  intro t ht' r hr x hx
  refine (hp t ht' hr x hx).trans (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_))
  have hr0 : 0 ≤ r := by
    have hv : 0 < ν.val := ν.2
    have htR : 0 < (t : ℝ) := ht'
    unfold r displacementMinScale
    positivity
  rw [div_eq_mul_inv, div_eq_mul_inv]
  exact mul_le_mul_of_nonpos_left hi (neg_nonpos.mpr hr0)

/-- The onset for the tail estimate in Lemma 7.11. -/
@[expose] def onset (p : ExitParameters) : ℝ := 48 * p.delta.1 ^ (-2 : ℤ)

theorem onset_pos (p : ExitParameters) : 0 < onset p := by
  have := p.delta.2.1
  unfold onset
  positivity

/-- The depth tail gives an exponential bound above the fixed onset,
with the logarithm shifted by one. -/
theorem threshold_tail (h : exitEstimates hd hg hP p b B) (hB : 0 < B)
    (hb : b ≤ B⁻¹ / (2 * onset p))
    (hr : 2 * Real.log 2 * B ≤ Threshold.exitThresholdRate γ)
    (ν : Ioi (0 : ℝ)) (m : ℤ) (z : Vec d) (u : ℝ) (hu : onset p ≤ u) :
    P.toMeasure {j | ENNReal.ofReal u < threshold hP p ν m z j} ≤
      ENNReal.ofReal (Real.exp (-(b * γ⁻¹ * gaussianLogScale γ ^ (-6 : ℤ) * u))) := by
  have hγ := hg.1
  have hL : 0 < |Real.log γ| :=
    abs_pos.mpr (Real.log_neg hγ (by linarith only [hg.2])).ne
  let r := Threshold.exitThresholdRate γ
  have hr0 : 0 < r := by unfold r Threshold.exitThresholdRate; positivity
  have hr' : r ≤ γ⁻¹ * |Real.log γ| ^ (-6 : ℤ) := by
    unfold r Threshold.exitThresholdRate
    simp only [show (-6 : ℤ) = -((6 : ℕ) : ℤ) by norm_num, zpow_neg, zpow_natCast]
    exact mul_le_mul_of_nonneg_left ((inv_le_inv₀ (by positivity) (by positivity)).mpr
      (pow_le_pow_left₀ hL.le (le_add_of_nonneg_left zero_le_one) _)) (by positivity)
  have ht (k : ℕ) (hk : 1 ≤ k) :
      P.toMeasure {j | (k : ℕ∞) < exitDepth hP p ν m z j} ≤
        ENNReal.ofReal (2 * Real.exp (-(B⁻¹ * r * (3 : ℝ)^k))) := by
    refine ((h ν m).2.2.2.1 z k hk).trans (ENNReal.ofReal_le_ofReal ?_)
    rw [mul_assoc B⁻¹ γ⁻¹]
    gcongr
  have ha : 2 * Real.log 2 ≤ B⁻¹ * r := by
    rw [inv_mul_eq_div, le_div_iff₀ hB]
    exact hr
  have he : 3 * (16 * p.delta.1 ^ (-2 : ℝ)) = onset p := by
    rw [show (-2 : ℝ) = ((-2 : ℤ) : ℝ) by norm_num, Real.rpow_intCast, onset]
    ring
  have hh := Threshold.measure_exitThreshold_gt_le_exp P.toMeasure (exitDepth hP p ν m z)
    p.delta.2.1 (p.delta.2.2.trans (by norm_num)) (hg.2.trans (by norm_num))
    (by positivity) ha ht (he.le.trans hu)
  rw [he, neg_mul, mul_div_right_comm] at hh
  refine hh.trans (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (neg_le_neg ?_)))
  rw [mul_assoc b γ⁻¹]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hb hr0.le)
    ((onset_pos p).le.trans hu)

end

end SpontaneousStochasticity.PathResults.Diffusive
