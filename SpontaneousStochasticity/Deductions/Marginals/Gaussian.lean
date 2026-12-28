module

public import SpontaneousStochasticity.Statements.Defs.PathLaw
public import Homogenization.Ambient.Euclidean
public import Mathlib.Probability.Distributions.Gaussian.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLog
public import Mathlib.Order.LiminfLimsup
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Homogenization.Sobolev.FiniteLpCoordinate

/-! # Gaussian projections and quenched tail decay -/

public section

namespace SpontaneousStochasticity.Deductions.Marginals

open Filter Homogenization MarkovProcess MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology ProbabilityTheory

noncomputable section

/-- A nondegenerate real Gaussian has a quadratic exponential lower bound
on the mass of a unit interval above a linearly growing threshold. -/
theorem gaussian_interval_lower (m x R : ℝ) (v : ℝ≥0) (hv : v ≠ 0) :
    ∃ D : ℝ, 0 < D ∧ ∀ r : ℝ, 1 ≤ r →
      ENNReal.ofReal (Real.exp (-D * r ^ 2)) ≤
        gaussianReal m v (Icc (x + r * R + 1) (x + r * R + 2)) := by
  let a := (Real.sqrt (2 * Real.pi * (v : ℝ)))⁻¹
  have ha : 0 < a := by dsimp [a]; positivity
  let B := |x - m| + |R| + 2
  let D := B ^ 2 / (2 * (v : ℝ)) + |Real.log a| + 1
  have hv' : 0 < (v : ℝ) := by exact_mod_cast (pos_iff_ne_zero.mpr hv)
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hD : 0 < D := by dsimp [D]; positivity
  refine ⟨D, hD, ?_⟩
  intro r hr
  let I := Icc (x + r * R + 1) (x + r * R + 2)
  have hvol : volume I = 1 := by
    dsimp [I]
    rw [Real.volume_Icc]
    rw [show x + r * R + 2 - (x + r * R + 1) = 1 by ring, ENNReal.ofReal_one]
  have hpdf : ∀ y ∈ I, Real.exp (-D * r ^ 2) ≤ gaussianPDFReal m v y := by
    intro y hy
    have hb : |y - (x + r * R)| ≤ 2 := abs_le.mpr ⟨by linarith [hy.1], by linarith [hy.2]⟩
    have hdist : |y - m| ≤ B * r := by
      calc
        |y - m| = |(y - (x + r * R)) + (x - m) + r * R| := by ring_nf
        _ ≤ |y - (x + r * R)| + |x - m| + |r * R| :=
          (abs_add_le ..).trans (add_le_add (abs_add_le ..) le_rfl)
        _ ≤ B * r := by
          rw [abs_mul, abs_of_nonneg (zero_le_one.trans hr)]
          dsimp [B]
          nlinarith [mul_nonneg (abs_nonneg (x - m)) (sub_nonneg.mpr hr)]
    have hs : (y - m) ^ 2 ≤ B ^ 2 * r ^ 2 := by
      rw [← mul_pow, ← sq_abs (y - m)]
      exact pow_le_pow_left₀ (abs_nonneg _) hdist 2
    have hlog : -D * r ^ 2 ≤ Real.log a - (y - m) ^ 2 / (2 * (v : ℝ)) := by
      have hden : 0 < 2 * (v : ℝ) := by positivity
      have hs' : (y - m) ^ 2 / (2 * (v : ℝ)) ≤ (B ^ 2 / (2 * (v : ℝ))) * r ^ 2 := by
        calc
          _ ≤ (B ^ 2 * r ^ 2) / (2 * (v : ℝ)) := div_le_div_of_nonneg_right hs hden.le
          _ = _ := by ring
      have hr2 : 1 ≤ r ^ 2 := by nlinarith
      have hl := mul_le_mul_of_nonneg_left hr2 (abs_nonneg (Real.log a))
      dsimp [D]
      nlinarith [neg_abs_le (Real.log a)]
    calc
      Real.exp (-D * r ^ 2) ≤ Real.exp (Real.log a - (y - m) ^ 2 / (2 * (v : ℝ))) :=
        Real.exp_le_exp.mpr hlog
      _ = gaussianPDFReal m v y := by
        rw [sub_eq_add_neg, Real.exp_add, Real.exp_log ha]
        unfold gaussianPDFReal a
        congr 1
        ring_nf
  rw [gaussianReal_apply m hv]
  calc
    ENNReal.ofReal (Real.exp (-D * r ^ 2)) =
        ∫⁻ _ in I, ENNReal.ofReal (Real.exp (-D * r ^ 2)) ∂volume := by
          rw [lintegral_const, Measure.restrict_apply MeasurableSet.univ, univ_inter, hvol, mul_one]
    _ ≤ ∫⁻ y in I, gaussianPDF m v y := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem (μ := volume) (s := I) measurableSet_Icc] with y hy
      exact ENNReal.ofReal_le_ofReal (hpdf y hy)

/-- The quadratic exponential lower bound is incompatible with a strictly
negative upper logarithmic rate at any exponent greater than two. -/
theorem quadratic_lower_excludes_superquadratic {p : ℝ → ℝ≥0∞}
    {q c : ℝ} (hq : 2 < q) (hc : 0 < c)
    (hu : limsup (fun r : ℝ => (Real.rpow r (-q) : EReal) * ENNReal.log (p r)) atTop ≤
      ((-c) : EReal)) (D : ℝ)
    (hl : ∀ r : ℝ, 1 ≤ r → ENNReal.ofReal (Real.exp (-D * r ^ 2)) ≤ p r) : False := by
  have hsmall : Tendsto (fun r : ℝ => D * r ^ (2 - q)) atTop (𝓝 0) := by
    have h := tendsto_rpow_neg_atTop (sub_pos.mpr hq)
    rw [neg_sub] at h
    simpa using h.const_mul D
  have he : ∀ᶠ r : ℝ in atTop, D * r ^ (2 - q) < c / 2 :=
    hsmall.eventually (gt_mem_nhds (by positivity))
  have hlarge : ∀ᶠ r : ℝ in atTop, (-(c / 2) : ℝ) ≤
      (Real.rpow r (-q) : EReal) * ENNReal.log (p r) := by
    filter_upwards [eventually_ge_atTop (1 : ℝ), he] with r hr hs
    have hr' : 0 < r := zero_lt_one.trans_le hr
    have hlog := ENNReal.log_monotone (hl r hr)
    rw [ENNReal.log_ofReal_of_pos (Real.exp_pos _), Real.log_exp] at hlog
    have hmul := mul_le_mul_of_nonneg_left hlog
      (show (0 : EReal) ≤ (Real.rpow r (-q) : EReal) by exact_mod_cast (Real.rpow_nonneg hr'.le _))
    refine le_trans ?_ hmul
    rw [← EReal.coe_mul]
    norm_cast
    have hh : Real.rpow r (-q) * (-D * r ^ 2) = -(D * Real.rpow r (2 - q)) := by
      calc
        _ = -D * (Real.rpow r (-q) * Real.rpow r 2) := by
          have htwo : Real.rpow r 2 = r ^ 2 := Real.rpow_two r
          rw [htwo]
          ring
        _ = _ := by
          have hadd : Real.rpow r (-q) * Real.rpow r 2 = Real.rpow r (-q + 2) :=
            (Real.rpow_add hr' _ _).symm
          rw [hadd, show -q + 2 = 2 - q by ring]
          ring
    rw [hh]
    change D * Real.rpow r (2 - q) < c / 2 at hs
    linarith
  have hlim := le_limsup_of_frequently_le hlarge.frequently
  have hbad : ((-(c / 2) : ℝ) : EReal) ≤ ((-c : ℝ) : EReal) := hlim.trans hu
  norm_cast at hbad
  linarith

/-- An atomless positive-time law with superquadratic displacement tails cannot
be Gaussian, even with a singular covariance matrix. -/
theorem not_gaussian_of_tail_and_atoms {d : ℕ} (μ : ProbabilityMeasure (ContinuousPath (Vec d)))
    (x : Vec d) (t : ℝ≥0) (R q c : ℝ) (hq : 2 < q) (hc : 0 < c)
    (hatom : ∀ y : Vec d, μ.toMeasure {w | w t = y} = 0)
    (htail : limsup (fun r : ℝ => (Real.rpow r (-q) : EReal) *
      ENNReal.log (μ.toMeasure {w | r * R < euclideanNorm (w t - x)})) atTop ≤
      ((-c) : EReal)) :
    ¬ IsGaussian (μ.toMeasure.map fun w => w t) := by
  intro hG
  let ν := μ.toMeasure.map (fun w : ContinuousPath (Vec d) => w t)
  let P (i : Fin d) : Vec d →L[ℝ] ℝ := ContinuousLinearMap.proj i
  let m (i : Fin d) : ℝ := ∫ y, P i y ∂ν
  let v (i : Fin d) : ℝ≥0 := (variance (P i) ν).toNNReal
  have hmap (i : Fin d) : ν.map (P i) = gaussianReal (m i) (v i) :=
    hG.map_eq_gaussianReal (P i)
  have heval : Measurable (fun w : ContinuousPath (Vec d) => w t) :=
    (ContinuousPath.continuous_eval t).measurable
  have hcoord (i : Fin d) : Measurable (fun w : ContinuousPath (Vec d) => w t i) :=
    (P i).continuous.measurable.comp heval
  have hproj (i : Fin d) : μ.toMeasure.map (fun w => w t i) = gaussianReal (m i) (v i) := by
    rw [← hmap i]
    change μ.toMeasure.map ((P i) ∘ fun w => w t) =
      (μ.toMeasure.map (fun w => w t)).map (P i)
    exact (Measure.map_map (P i).continuous.measurable heval).symm
  by_cases hv : ∃ i, v i ≠ 0
  · obtain ⟨i, hi⟩ := hv
    obtain ⟨D, _, hD⟩ := gaussian_interval_lower (m i) (x i) R (v i) hi
    apply quadratic_lower_excludes_superquadratic hq hc htail D
    intro r hr
    let I := Icc (x i + r * R + 1) (x i + r * R + 2)
    calc
      ENNReal.ofReal (Real.exp (-D * r ^ 2)) ≤ gaussianReal (m i) (v i) I := hD r hr
      _ = μ.toMeasure ((fun w => w t i) ⁻¹' I) := by
        rw [← hproj i, Measure.map_apply (hcoord i) measurableSet_Icc]
      _ ≤ μ.toMeasure {w | r * R < euclideanNorm (w t - x)} := by
        apply measure_mono
        intro w hw
        have hw' : x i + r * R + 1 ≤ w t i := hw.1
        have hn := abs_coordinate_le_euclideanNorm (w t - x) i
        have ha := le_abs_self ((w t - x) i)
        change r * R < euclideanNorm (w t - x)
        change |w t i - x i| ≤ euclideanNorm (w t - x) at hn
        change w t i - x i ≤ |w t i - x i| at ha
        linarith
  · push Not at hv
    have hae (i : Fin d) : ∀ᵐ w ∂μ.toMeasure, w t i = m i := by
      apply (ae_map_iff (hcoord i).aemeasurable (measurableSet_singleton (m i))).mp
      rw [hproj i, hv i, gaussianReal_zero_var]
      exact ae_eq_dirac id
    have heq : ∀ᵐ w ∂μ.toMeasure, w t = m := by
      filter_upwards [ae_all_iff.mpr hae] with w hw
      exact funext hw
    have hmass := (mem_ae_iff_prob_eq_one (μ := μ.toMeasure)
      (heval (measurableSet_singleton m))).mp heq
    change μ.toMeasure {w | w t = m} = 1 at hmass
    rw [hatom m] at hmass
    exact zero_ne_one hmass

end
end SpontaneousStochasticity.Deductions.Marginals
