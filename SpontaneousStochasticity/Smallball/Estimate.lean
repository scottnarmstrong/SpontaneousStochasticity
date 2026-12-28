module

public import SpontaneousStochasticity.Statements.Defs.BoundedLipschitzDist
public import SpontaneousStochasticity.Statements.Defs.GaussianLaw
public import SpontaneousStochasticity.Statements.Defs.RescaledDifferenceLaw
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Constructions.Pi

/-! # Gaussian comparison for closed balls at fixed time -/

public section

namespace SpontaneousStochasticity.Smallball

open Homogenization MeasureTheory ProbabilityTheory

open scoped NNReal ENNReal BoundedContinuousFunction

private theorem continuous_euclideanDist_right {d : ℕ} (y : Vec d) :
    Continuous (fun x => euclideanDist x y) := by
  simp_rw [euclideanDist_eq_norm_sub_ofVec]
  exact ((PiLp.continuous_toLp 2 _).sub continuous_const).norm

private theorem euclideanDist_reverse_triangle {d : ℕ} (x z y : Vec d) :
    |euclideanDist x y - euclideanDist z y| ≤ euclideanDist x z := by
  simp only [euclideanDist_eq_norm_sub_ofVec]
  convert abs_norm_sub_norm_le (HilbertVec.ofVec x - HilbertVec.ofVec y)
    (HilbertVec.ofVec z - HilbertVec.ofVec y) using 2
  abel

private theorem integral_cutoff_le {d : ℕ} (mu : ProbabilityMeasure (Vec d))
    (g : Vec d →ᵇ ℝ) (s : Set (Vec d)) (hs : MeasurableSet s)
    (hg : ∀ x, g x ≤ s.indicator (fun _ => (1 : ℝ)) x) :
    (∫ x, g x ∂mu.toMeasure) ≤ (mu.toMeasure s).toReal := by
  have h := integral_mono (g.integrable mu.toMeasure) ((integrable_const _).indicator hs) hg
  simpa [integral_indicator, hs, measureReal_def] using h

private theorem measure_closedBall_le_integral {d : ℕ} (mu : ProbabilityMeasure (Vec d))
    (g : Vec d →ᵇ ℝ) (s : Set (Vec d)) (hs : MeasurableSet s)
    (hg : ∀ x, s.indicator (fun _ => (1 : ℝ)) x ≤ g x) :
    (mu.toMeasure s).toReal ≤ ∫ x, g x ∂mu.toMeasure := by
  have h := integral_mono ((integrable_const _).indicator hs) (g.integrable mu.toMeasure) hg
  simpa [integral_indicator, hs, measureReal_def] using h

private theorem gaussianLaw_diagonal_toMeasure {d : ℕ} (v : ℝ≥0)
    (hv : (Matrix.diagonal (fun _ : Fin d => (v : ℝ))).PosSemidef) :
    (gaussianLaw (0 : Vec d) (Matrix.diagonal (fun _ => (v : ℝ))) hv).toMeasure =
      Measure.pi (fun _ : Fin d => gaussianReal 0 v) := by
  let mu := Measure.pi (fun _ : Fin d => gaussianReal 0 v)
  have hc : Continuous (HilbertVec.ofVec : Vec d → HilbertVec d) := PiLp.continuous_toLp 2 _
  have hc' : Continuous (HilbertVec.toVec : HilbertVec d → Vec d) := PiLp.continuous_ofLp 2 _
  have h : mu.map HilbertVec.ofVec =
      multivariateGaussian (0 : HilbertVec d) (Matrix.diagonal (fun _ => (v : ℝ))) := by
    apply Measure.ext_of_charFun
    ext x
    rw [charFun_pi, charFun_multivariateGaussian hv]
    simp_rw [charFun_gaussianReal, ← Complex.exp_sum]
    congr 1
    simp only [inner_zero_right, Complex.ofReal_zero, mul_zero, zero_mul, zero_sub,
      dotProduct, Matrix.mulVec_diagonal, Complex.ofReal_sum, Complex.ofReal_mul,
      pow_two]
    rw [Finset.sum_div, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  change (multivariateGaussian (0 : HilbertVec d)
    (Matrix.diagonal (fun _ => (v : ℝ)))).map HilbertVec.toVec = mu
  rw [← h, Measure.map_map hc'.measurable hc.measurable]
  simp [Function.comp_def]

private theorem gaussianReal_closedBall_le (v : ℝ≥0) (hv : 1 ≤ v)
    (y r : ℝ) :
    gaussianReal 0 v (Metric.closedBall y r) ≤ ENNReal.ofReal (2 * r) := by
  have hv0 : v ≠ 0 := ne_of_gt (zero_lt_one.trans_le hv)
  have hv1 : (1 : ℝ) ≤ v := by exact_mod_cast hv
  have hd (x : ℝ) : gaussianPDF 0 v x ≤ 1 := by
    rw [gaussianPDF, ← ENNReal.ofReal_one]
    apply ENNReal.ofReal_le_ofReal
    unfold gaussianPDFReal
    have hπ := Real.pi_gt_three
    have hs : 1 ≤ Real.sqrt (2 * Real.pi * (v : ℝ)) := by
      rw [← Real.sqrt_one]
      apply Real.sqrt_le_sqrt
      calc
        1 ≤ 2 * Real.pi := by linarith
        _ ≤ 2 * Real.pi * v := le_mul_of_one_le_right (by positivity) hv1
    calc
      _ ≤ 1 * Real.exp _ := mul_le_mul_of_nonneg_right (inv_le_one_of_one_le₀ hs)
        (Real.exp_nonneg _)
      _ ≤ 1 := by
        rw [one_mul]
        exact Real.exp_le_one_iff.mpr
          (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity))
  rw [gaussianReal_of_var_ne_zero _ hv0, withDensity_apply _ Metric.isClosed_closedBall.measurableSet]
  calc
    _ ≤ ∫⁻ _ in Metric.closedBall y r, (1 : ℝ≥0∞) := lintegral_mono hd
    _ = _ := by
      rw [lintegral_const, Measure.restrict_apply_univ, one_mul, Real.closedBall_eq_Icc,
        Real.volume_Icc]
      congr 1
      ring

private theorem gaussianLaw_closedBall_le {d : ℕ} (v : ℝ≥0) (hv : 1 ≤ v)
    (hS : (Matrix.diagonal (fun _ : Fin d => (v : ℝ))).PosSemidef)
    (y : Vec d) (r : ℝ) (hr : 0 ≤ r) :
    (gaussianLaw (0 : Vec d) (Matrix.diagonal (fun _ => (v : ℝ))) hS).toMeasure
      (Metric.closedBall y r) ≤ ENNReal.ofReal ((2 * r) ^ d) := by
  rw [gaussianLaw_diagonal_toMeasure, closedBall_pi y hr, Measure.pi_pi,
    ENNReal.ofReal_pow (by positivity)]
  simpa only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] using
    Finset.prod_le_prod (s := Finset.univ)
      (fun i (_ : i ∈ Finset.univ) => gaussianReal_closedBall_le v hv (y i) r)

private theorem bl_test {d : ℕ} (mu eta : ProbabilityMeasure (Vec d))
    (g : Vec d →ᵇ ℝ) (K : ℝ) (hK : 0 ≤ K) (hn : ‖g‖ + K ≤ 1)
    (hlip : ∀ x y, |g x - g y| ≤ K * euclideanDist x y) :
    |(∫ x, g x ∂mu.toMeasure) - (∫ x, g x ∂eta.toMeasure)| ≤
      boundedLipschitzDist mu eta := by
  unfold boundedLipschitzDist
  apply le_csSup
  · refine ⟨2, ?_⟩
    rintro a ⟨f, L, hL, hf, _, rfl⟩
    have hm := f.norm_integral_le_norm mu.toMeasure
    have he := f.norm_integral_le_norm eta.toMeasure
    have h := abs_sub_le (∫ x, f x ∂mu.toMeasure) 0 (∫ x, f x ∂eta.toMeasure)
    rw [sub_zero, zero_sub, abs_neg] at h
    rw [Real.norm_eq_abs] at hm he
    linarith
  · exact ⟨g, K, hK, hn, hlip, rfl⟩

private theorem bl_compare_cutoff {d : ℕ} (mu eta : ProbabilityMeasure (Vec d))
    (g : Vec d →ᵇ ℝ) (K : ℝ) (hK : 0 ≤ K) (hn : ‖g‖ ≤ 1)
    (hlip : ∀ x y, |g x - g y| ≤ K * euclideanDist x y) :
    (∫ x, g x ∂mu.toMeasure) ≤ (∫ x, g x ∂eta.toMeasure) +
      (1 + K) * boundedLipschitzDist mu eta := by
  let c : ℝ := 1 + K
  have hc : 0 < c := by dsimp [c]; positivity
  have hci : 0 ≤ c⁻¹ := inv_nonneg.mpr hc.le
  let f := c⁻¹ • g
  have h := bl_test mu eta f (c⁻¹ * K) (mul_nonneg hci hK)
    (by
      change ‖c⁻¹ • g‖ + c⁻¹ * K ≤ 1
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hci, ← mul_add]
      have hn' : ‖g‖ + K ≤ c := by dsimp [c]; linarith only [hn]
      exact (mul_le_mul_of_nonneg_left hn' hci).trans_eq (inv_mul_cancel₀ hc.ne'))
    (fun x y => by
      change |c⁻¹ * g x - c⁻¹ * g y| ≤ c⁻¹ * K * euclideanDist x y
      rw [← mul_sub, abs_mul, abs_of_nonneg hci, mul_assoc]
      exact mul_le_mul_of_nonneg_left (hlip x y) hci)
  simp only [f, BoundedContinuousFunction.coe_smul, smul_eq_mul, integral_const_mul,
    ← mul_sub, abs_mul, abs_of_nonneg hci] at h
  have hh := (mul_le_mul_of_nonneg_left (le_abs_self _) hci).trans h
  rw [← div_eq_inv_mul, div_le_iff₀ hc] at hh
  dsimp only [c] at hh
  linarith only [hh]

private theorem euclideanBall_subset_closedBall {d : ℕ} (y : Vec d) (r : ℝ) (hr : 0 ≤ r) :
    {x | euclideanDist x y ≤ r} ⊆ Metric.closedBall y r := by
  intro x hx
  rw [Metric.mem_closedBall, dist_eq_norm, pi_norm_le_iff_of_nonneg hr]
  intro i
  exact (HilbertVec.abs_apply_le_norm (HilbertVec.ofVec (x - y)) i).trans
    ((euclideanNorm_eq_norm_ofVec (x - y)).symm ▸ hx)

private theorem smallball_cutoff_bound {d : ℕ} (v : ℝ≥0) (hv : 1 ≤ v)
    (hS : (Matrix.diagonal (fun _ : Fin d => (v : ℝ))).PosSemidef)
    (mu : ProbabilityMeasure (Vec d)) (y : Vec d) (r ρ : ℝ)
    (hρ : 0 < ρ) (hrρ : r ≤ ρ) :
    (mu.toMeasure {x | euclideanDist x y ≤ r}).toReal ≤
      (4 * ρ) ^ d + (1 + ρ⁻¹) *
        boundedLipschitzDist mu (gaussianLaw (0 : Vec d) _ hS) := by
  let eta := gaussianLaw (0 : Vec d) _ hS
  let f : Vec d → ℝ := fun x => max (1 - max (euclideanDist x y - r) 0 / ρ) 0
  have hfcont : Continuous f := by
    dsimp only [f]
    exact (continuous_const.sub (((continuous_euclideanDist_right y).sub
      continuous_const).max continuous_const |>.div_const _)).max continuous_const
  have hf0 (x) : 0 ≤ f x := le_max_right _ _
  have hf1 (x) : f x ≤ 1 := by
    exact max_le (sub_le_self _ (div_nonneg (le_max_right _ _) hρ.le)) zero_le_one
  let g : Vec d →ᵇ ℝ := BoundedContinuousFunction.mkOfBound ⟨f, hfcont⟩ 1 fun x z => by
    change dist (f x) (f z) ≤ 1
    rw [Real.dist_eq]
    exact abs_le.mpr ⟨by linarith [hf0 x, hf1 z], by linarith [hf1 x, hf0 z]⟩
  have hlip (x z : Vec d) : |g x - g z| ≤ ρ⁻¹ * euclideanDist x z := by
    change |f x - f z| ≤ _
    unfold f
    apply (abs_max_sub_max_le_abs _ _ _).trans
    rw [sub_sub_sub_cancel_left, abs_sub_comm, ← sub_div, abs_div, abs_of_pos hρ, div_eq_inv_mul]
    apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr hρ.le)
    exact (abs_max_sub_max_le_abs _ _ _).trans (by
      rw [sub_sub_sub_cancel_right]
      exact euclideanDist_reverse_triangle x z y)
  have hlo : (mu.toMeasure {x | euclideanDist x y ≤ r}).toReal ≤
      ∫ x, g x ∂mu.toMeasure := by
    apply measure_closedBall_le_integral mu g _ (measurableSet_le
      (continuous_euclideanDist_right y).measurable measurable_const)
    intro x
    by_cases hx : euclideanDist x y ≤ r
    · have hxr : x ∈ {x | euclideanDist x y ≤ r} := hx
      rw [Set.indicator_of_mem hxr]
      change 1 ≤ f x
      simp [f, max_eq_right (sub_nonpos.mpr hx)]
    · have hxr : x ∉ {x | euclideanDist x y ≤ r} := hx
      rw [Set.indicator_of_notMem hxr]
      exact hf0 x
  have hhi : (∫ x, g x ∂eta.toMeasure) ≤
      (eta.toMeasure (Metric.closedBall y (2 * ρ))).toReal := by
    apply integral_cutoff_le eta g _ Metric.isClosed_closedBall.measurableSet
    intro x
    by_cases hx : x ∈ Metric.closedBall y (2 * ρ)
    · rw [Set.indicator_of_mem hx]
      exact hf1 x
    · rw [Set.indicator_of_notMem hx]
      have hdist : 2 * ρ < euclideanDist x y :=
        lt_of_not_ge (fun h => hx (euclideanBall_subset_closedBall y _ (by positivity) h))
      have hdiv : 1 ≤ max (euclideanDist x y - r) 0 / ρ := by
        apply (le_div_iff₀ hρ).mpr
        exact (show 1 * ρ ≤ euclideanDist x y - r by linarith).trans (le_max_left _ _)
      exact max_le (sub_nonpos.mpr hdiv) le_rfl
  have hGauss : (eta.toMeasure (Metric.closedBall y (2 * ρ))).toReal ≤ (4 * ρ) ^ d := by
    have hh := ENNReal.toReal_mono ENNReal.ofReal_ne_top
      (gaussianLaw_closedBall_le v hv hS y (2 * ρ) (by positivity))
    rw [ENNReal.toReal_ofReal (by positivity)] at hh
    convert hh using 2; ring
  exact hlo.trans <| (bl_compare_cutoff mu eta g ρ⁻¹ (inv_nonneg.mpr hρ.le)
    ((BoundedContinuousFunction.norm_le zero_le_one).mpr
      (fun x => by
        change ‖f x‖ ≤ 1
        rw [Real.norm_eq_abs, abs_of_nonneg (hf0 x)]
        exact hf1 x))
    hlip).trans (add_le_add_left (hhi.trans hGauss) _)

private theorem smallball_bound {d : ℕ} (v : ℝ≥0) (hv : 1 ≤ v)
    (hS : (Matrix.diagonal (fun _ : Fin d => (v : ℝ))).PosSemidef)
    (mu : ProbabilityMeasure (Vec d)) (y : Vec d) (r : ℝ) (hr : 0 < r) :
    mu.toMeasure {x | euclideanDist x y ≤ r} ≤ ENNReal.ofReal
      (((4 : ℝ) ^ d + 2) * (r ^ d + Real.rpow
        (boundedLipschitzDist mu (gaussianLaw (0 : Vec d) _ hS)) ((d : ℝ) / (d + 1)))) := by
  let eta := gaussianLaw (0 : Vec d) _ hS
  let ε := boundedLipschitzDist mu eta
  let a : ℝ := (d : ℝ) / (d + 1)
  let b : ℝ := 1 / ((d : ℝ) + 1)
  have hε : 0 ≤ ε := (abs_nonneg _).trans <|
    bl_test mu eta 0 0 le_rfl (by simp) (by simp)
  have ha : 0 ≤ a := by dsimp [a]; positivity
  have hb : 0 < b := by dsimp [b]; positivity
  have hab : a + b = 1 := by
    dsimp [a, b]
    rw [← add_div, div_self (by positivity)]
  have he : 0 ≤ ε ^ a := Real.rpow_nonneg hε _
  have hC : (1 : ℝ) ≤ (4 : ℝ)^d + 2 := by
    have hc0 : 0 ≤ (4 : ℝ)^d := by positivity
    linarith only [hc0]
  by_cases hlarge : 1 ≤ ε
  · have hpow : 1 ≤ ε ^ a := Real.one_le_rpow hlarge ha
    refine (measure_mono (Set.subset_univ _) : mu.toMeasure _ ≤ mu.toMeasure Set.univ).trans ?_
    rw [measure_univ, ← ENNReal.ofReal_one]
    apply ENNReal.ofReal_le_ofReal
    exact one_le_mul_of_one_le_of_one_le hC
      (hpow.trans (le_add_of_nonneg_left (pow_nonneg hr.le _)))
  let ρ := max r (ε ^ b)
  have hρ : 0 < ρ := hr.trans_le (le_max_left _ _)
  have hρd : ρ ^ d ≤ r ^ d + ε ^ a := by
    have hpow : (ε ^ b) ^ d = ε ^ a := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hε]
      congr 1
      dsimp [b, a]
      ring
    rcases le_total r (ε ^ b) with h | h
    · rw [show ρ = ε ^ b from max_eq_right h, hpow]
      exact le_add_of_nonneg_left (pow_nonneg hr.le _)
    · rw [show ρ = r from max_eq_left h]
      exact le_add_of_nonneg_right he
  have herr : (1 + ρ⁻¹) * ε ≤ 2 * ε ^ a := by
    have hεdiv : ε / ρ ≤ ε ^ a := by
      apply (div_le_iff₀ hρ).mpr
      calc
        ε = ε ^ a * ε ^ b := by rw [← Real.rpow_add' hε (by rw [hab]; norm_num), hab,
          Real.rpow_one]
        _ ≤ ε ^ a * ρ := mul_le_mul_of_nonneg_left (le_max_right _ _) he
    have hεpow : ε ≤ ε ^ a := by
      have ha1 : a ≤ 1 := by linarith only [hab, hb]
      calc
        ε = ε ^ (1 : ℝ) := (Real.rpow_one _).symm
        _ ≤ ε ^ a := Real.rpow_le_rpow_of_exponent_ge' hε (le_of_not_ge hlarge) ha ha1
    rw [add_mul, one_mul, ← div_eq_inv_mul, two_mul]
    exact add_le_add hεpow hεdiv
  rw [← ENNReal.ofReal_toReal (measure_ne_top mu.toMeasure _)]
  apply ENNReal.ofReal_le_ofReal
  calc
    _ ≤ (4 * ρ) ^ d + (1 + ρ⁻¹) * ε :=
      smallball_cutoff_bound v hv hS mu y r ρ hρ (le_max_left _ _)
    _ ≤ ((4 : ℝ)^d + 2) * (r ^ d + ε ^ a) := by
      rw [mul_pow, add_mul ((4 : ℝ)^d)]
      exact add_le_add (mul_le_mul_of_nonneg_left hρd (show 0 ≤ (4 : ℝ)^d by positivity))
        (herr.trans (mul_le_mul_of_nonneg_left
          (le_add_of_nonneg_left (pow_nonneg hr.le _)) (by norm_num)))

/-- Proposition 2.10, Step 4. The constant is uniform in the law, center and radius. -/
theorem smallball_gaussianLaw_two (d : ℕ) :
    ∃ Cd : ℝ, 0 < Cd ∧ ∀ (mu : ProbabilityMeasure (Vec d)) (y : Vec d) (r : ℝ), 0 < r →
      mu.toMeasure {x | euclideanDist x y ≤ r} ≤ ENNReal.ofReal
        (Cd * (r ^ d + Real.rpow (boundedLipschitzDist mu
          (gaussianLaw (0 : Vec d) (Matrix.diagonal fun _ => 2)
            (Matrix.PosSemidef.diagonal fun _ => by norm_num))) ((d : ℝ) / (d + 1)))) := by
  refine ⟨4 ^ d + 2, by positivity, fun mu y r hr => ?_⟩
  exact smallball_bound 2 (by norm_num) (Matrix.PosSemidef.diagonal fun _ => by norm_num)
    mu y r hr

open MarkovProcess

/-- Closed balls for the difference of two independent paths at positive time.
The centering and radius are in units of the inviscid spreading length. -/
theorem smallball_rescaledDifferenceLaw_four (d : ℕ) :
    ∃ Cd : ℝ, 0 < Cd ∧ ∀ {gamma cstar : ℝ}
      (hg : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32) (hcstar : 0 < cstar)
      (t : ℝ≥0) (ht : 0 < t) (L : PathLaw d) (y : Vec d) (r : ℝ), 0 < r →
      let R := inviscidSpreadingLength hg hcstar t
      let eta := gaussianLaw (0 : Vec d) (Matrix.diagonal fun _ => 4)
        (Matrix.PosSemidef.diagonal fun _ => by norm_num)
      (L.toMeasure.prod L.toMeasure)
        {w : ContinuousPath (Vec d) × ContinuousPath (Vec d) |
          euclideanDist (w.1 t - w.2 t) (R • y) ≤ R * r} ≤ ENNReal.ofReal
        (Cd * (r ^ d + Real.rpow (boundedLipschitzDist
          (rescaledDifferenceLaw hg hcstar t ht L) eta) ((d : ℝ) / (d + 1)))) := by
  refine ⟨4 ^ d + 2, by positivity, ?_⟩
  intro gamma cstar hg hcstar t ht L y r hr R eta
  have hR : 0 < R := by
    change 0 < Real.rpow (Real.sqrt (cstar / gamma) * (t : ℝ)) _
    exact Real.rpow_pos_of_pos
      (mul_pos (Real.sqrt_pos_of_pos (div_pos hcstar hg.1)) (by exact_mod_cast ht)) _
  let f : ContinuousPath (Vec d) × ContinuousPath (Vec d) → Vec d :=
    fun w => R⁻¹ • (w.1 t - w.2 t)
  have hf : Continuous f := by
    dsimp only [f]
    exact (((ContinuousPath.continuous_eval t).comp
      (continuous_fst : Continuous (Prod.fst :
        ContinuousPath (Vec d) × ContinuousPath (Vec d) → ContinuousPath (Vec d)))).sub
      ((ContinuousPath.continuous_eval t).comp continuous_snd)).const_smul R⁻¹
  have hs : MeasurableSet {z | euclideanDist z y ≤ r} :=
    measurableSet_le (continuous_euclideanDist_right y).measurable measurable_const
  have hpre : f ⁻¹' {z | euclideanDist z y ≤ r} =
      {w | euclideanDist (w.1 t - w.2 t) (R • y) ≤ R * r} := by
    ext w
    change euclideanDist (R⁻¹ • (w.1 t - w.2 t)) y ≤ r ↔
      euclideanDist (w.1 t - w.2 t) (R • y) ≤ R * r
    have hdist : euclideanDist (R⁻¹ • (w.1 t - w.2 t)) y =
        euclideanDist (w.1 t - w.2 t) (R • y) / R := by
      conv_lhs => arg 2; rw [show y = R⁻¹ • (R • y) by
        rw [smul_smul, inv_mul_cancel₀ hR.ne', one_smul]]
      rw [euclideanDist_smul, abs_of_nonneg (inv_nonneg.mpr hR.le), div_eq_inv_mul]
    rw [hdist, div_le_iff₀ hR, mul_comm r R]
  rw [← hpre, ← Measure.map_apply hf.measurable hs]
  change (rescaledDifferenceLaw hg hcstar t ht L).toMeasure _ ≤ _
  exact smallball_bound 4 (by norm_num) (Matrix.PosSemidef.diagonal fun _ => by norm_num)
    (rescaledDifferenceLaw hg hcstar t ht L) y r hr

end SpontaneousStochasticity.Smallball
