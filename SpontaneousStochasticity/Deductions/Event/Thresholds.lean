module

public import SpontaneousStochasticity.Deductions.Event.Selection
import SpontaneousStochasticity.Threshold.Smallness

/-! # Uniform exponential tails for literal exit thresholds -/

public section

namespace SpontaneousStochasticity.Deductions.Event

open Filter Homogenization MarkovProcess MeasureTheory Set Threshold Viscous PathResults
open scoped ENNReal NNReal Topology

private theorem centered_exitThresholdRate_le {gamma : ℝ} (hg : 0 < gamma)
    (hg1 : gamma ≤ Real.exp (-1)) :
    exitThresholdRate gamma ≤ gamma⁻¹ * |Real.log gamma| ^ (-6 : ℤ) := by
  have hlog : Real.log gamma ≤ -1 := by
    simpa only [Real.log_exp] using Real.log_le_log hg hg1
  have hL : 0 < |Real.log gamma| := abs_pos.mpr (by linarith only [hlog])
  have hmono : |Real.log gamma| ^ (6 : ℕ) ≤ (1 + |Real.log gamma|) ^ (6 : ℕ) :=
    pow_le_pow_left₀ hL.le (by linarith) _
  unfold exitThresholdRate
  simp only [show (-6 : ℤ) = -((6 : ℕ) : ℤ) by norm_num, zpow_neg, zpow_natCast]
  exact mul_le_mul_of_nonneg_left
    ((inv_le_inv₀ (by positivity) (by positivity)).2 hmono) (inv_nonneg.mpr hg.le)

/-- The literal exit depths give a uniform exponential tail for all the centered dyadic thresholds. -/
theorem uniform_exits (hEx : cubeExitsStmt) (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ) (hcstar : 0 < cstar) :
    ∃ (g : Ioc (0 : ℝ) (1/32)) (p : ExitParameters) (b D c C : ℝ), 0 < b ∧ 0 < D ∧ 0 < c ∧
    ∀ (γ : ℝ) (hγ : 0 < γ ∧ γ ≤ g.1),
      ∀ (P : ProbabilityMeasure (ShellSequence d)) (hP : ShellLaw d γ cstar P),
        exitEstimates hd ⟨hγ.1, hγ.2.trans g.2.2⟩ hP p b D ∧
        ∀ (m : ℤ) (l : ℕ+),
          let S := threshold hP p (Cellprob.cellDyadicViscosity l.val) m 0
          Measurable S ∧ (∀ u : ℝ, 0 ≤ u →
            P.toMeasure {j | ENNReal.ofReal u < S j} ≤ ENNReal.ofReal (C * Real.exp (-c * u))) ∧
          ∀ᵐ j ∂P.toMeasure, S j < ⊤ := by
  let : NeZero d := ⟨by omega⟩
  obtain ⟨gD, p, b, D, hb, hD, hdepth⟩ := hEx d hd cstar hcstar
  let delta := p.delta.1
  have hdelta : delta ∈ Ioc (0 : ℝ) (1 / 4) := p.delta.2
  let u0 := 3 * (16 * delta ^ (-2 : ℝ))
  have hu0 : 0 < u0 := by dsimp only [u0]; have := hdelta.1; positivity
  let c := min (D⁻¹ / (2 * u0)) D⁻¹
  have hc : 0 < c := lt_min (by positivity) (inv_pos.mpr hD)
  let A := max (2 * Real.log 2 * D) 1
  have hA : 0 < A := zero_lt_one.trans_le (le_max_right _ _)
  obtain ⟨gA, hgA, hAcut⟩ := exists_exitThresholdRate_ge A hA
  let g0 := min gD.1 (min gA (Real.exp (-1)))
  have hg0 : g0 ∈ Ioc (0 : ℝ) (1 / 32) :=
    ⟨lt_min gD.2.1 (lt_min hgA (Real.exp_pos _)), (min_le_left _ _).trans gD.2.2⟩
  refine ⟨⟨g0, hg0⟩, p, b, D, c, Real.exp (c * u0), hb, hD, hc, ?_⟩
  intro gamma hg P hP
  have hmain := hdepth gamma ⟨hg.1, hg.2.trans (min_le_left _ _)⟩ P hP
  refine ⟨hmain, ?_⟩
  intro m l S
  let nu := Cellprob.cellDyadicViscosity l.val
  let Y := exitDepth hP p nu m 0
  have hgA' : gamma ≤ gA := hg.2.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hge : gamma ≤ Real.exp (-1) := hg.2.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hrate := hAcut gamma hg.1 hgA'
  have hrate1 : 1 ≤ exitThresholdRate gamma := (le_max_right _ _).trans hrate
  have haRate := zero_lt_one.trans_le hrate1
  have hlog := centered_exitThresholdRate_le hg.1 hge
  have htail := (hmain nu m).2.2.2.1 0
  have hSm : Measurable S := (measurable_exitThreshold _ _).comp ((hmain nu m).1 0)
  have hraw (N : ℕ) (hN : 1 ≤ N) : P.toMeasure {j | (N : ℕ∞) < Y j} ≤
      ENNReal.ofReal (2 * Real.exp (-(D⁻¹ * exitThresholdRate gamma * (3 : ℝ) ^ N))) := by
    refine (htail N hN).trans (ENNReal.ofReal_le_ofReal ?_)
    apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr _) (by norm_num)
    apply neg_le_neg
    rw [mul_assoc D⁻¹ gamma⁻¹]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hlog (inv_nonneg.mpr hD.le)) (by positivity)
  have ha : 0 < D⁻¹ * exitThresholdRate gamma := by positivity
  have ha2 : 2 * Real.log 2 ≤ D⁻¹ * exitThresholdRate gamma := by
    rw [inv_mul_eq_div, le_div_iff₀ hD]
    exact (le_max_left _ _).trans hrate
  have hfirst (u : ℝ) (hu : u0 ≤ u) : P.toMeasure {j | ENNReal.ofReal u < S j} ≤
      ENNReal.ofReal (Real.exp (-(c * exitThresholdRate gamma * u))) := by
    refine (measure_exitThreshold_gt_le_exp P.toMeasure Y hdelta.1
      (hdelta.2.trans (by norm_num)) ((hg.2.trans hg0.2).trans (by norm_num)) ha ha2 hraw hu).trans ?_
    apply ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr _)
    rw [neg_mul, show D⁻¹ * exitThresholdRate gamma / (2 * u0) =
      (D⁻¹ / (2 * u0)) * exitThresholdRate gamma by ring]
    exact neg_le_neg (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (min_le_left _ _) haRate.le) (hu0.le.trans hu))
  refine ⟨hSm, ?_, ?_⟩
  · exact measure_exitThreshold_gt_le_uniform P.toMeasure S hc
      (le_mul_of_one_le_right hc.le hrate1) hu0.le (fun u hu => by
        simpa only [neg_mul] using hfirst u hu)
  · exact threshold_finite P.toMeasure hc (measure_exitThreshold_gt_le_uniform P.toMeasure S hc
      (le_mul_of_one_le_right hc.le hrate1) hu0.le (fun u hu => by
        simpa only [neg_mul] using hfirst u hu))

end SpontaneousStochasticity.Deductions.Event
