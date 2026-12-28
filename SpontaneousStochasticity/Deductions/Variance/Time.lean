module

public import SpontaneousStochasticity.Coverage.Stationary.Occupation
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-! # The discounted time triangle

The square of a time integral splits into two equal ordered integrals. A
translation of the later time leaves a second exponential weight on the
earlier time.
-/

public section

namespace SpontaneousStochasticity.Deductions.Variance

open Coverage Filter MarkovProcess.Semigroup MeasureTheory Set

theorem discounted_time_ae_pos (lam : PositiveShift) :
    ∀ᵐ t ∂stationaryTimeMeasure lam, 0 < t :=
  (withDensity_absolutelyContinuous _ _).ae_le
    (ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioi)

theorem discounted_time_real_univ (lam : PositiveShift) :
    (stationaryTimeMeasure lam).real univ = (lam : ℝ)⁻¹ := by
  rw [← mul_one ((stationaryTimeMeasure lam).real univ), ← smul_eq_mul,
    ← integral_const, stationaryTime_integral]
  simpa only [mul_one] using
    StronglyContinuousContractionSemigroup.integral_exp_neg_mul_Ioi_zero lam.2

private theorem discounted_time_ae_ne (lam : PositiveShift) (s : ℝ) :
    ∀ᵐ t ∂stationaryTimeMeasure lam, t ≠ s := by
  rw [ae_iff]
  have hz : (volume.restrict (Ioi (0 : ℝ))) {s} = 0 := measure_singleton s
  simpa only [not_not, Set.ofPred_eq_eq_singleton, stationaryTimeMeasure] using
    (withDensity_absolutelyContinuous _ _) (s := {s}) hz

/-- Symmetry of the time square gives twice the integral over the strictly
ordered times. The diagonal has zero discounted time measure. -/
theorem discounted_square (lam : PositiveShift) {a : ℝ → ℝ}
    (ha : Measurable a) {C : ℝ} (hb : ∀ t, ‖a t‖ ≤ C) :
    (∫ t, a t ∂stationaryTimeMeasure lam) ^ 2 =
      2 * ∫ s, a s * (∫ t in Ioi s, a t ∂stationaryTimeMeasure lam)
        ∂stationaryTimeMeasure lam := by
  let τ := stationaryTimeMeasure lam
  let K (p : ℝ × ℝ) := a p.1 * a p.2
  let U : Set (ℝ × ℝ) := {p | p.1 < p.2}
  let D : Set (ℝ × ℝ) := {p | p.2 < p.1}
  have hU : MeasurableSet U := measurableSet_lt measurable_fst measurable_snd
  have hD : MeasurableSet D := measurableSet_lt measurable_snd measurable_fst
  have hK : Integrable K (τ.prod τ) :=
    Integrable.of_bound ((ha.comp measurable_fst).mul (ha.comp measurable_snd)).aestronglyMeasurable
      (C * C) (ae_of_all _ fun p => by
        dsimp only [K]
        rw [norm_mul]
        exact mul_le_mul (hb p.1) (hb p.2) (norm_nonneg _) ((norm_nonneg (a p.1)).trans (hb p.1)))
  have hUi := hK.indicator hU
  have hDi := hK.indicator hD
  have hslice (s : ℝ) :
      (∫ t, K (s, t) ∂τ) =
        (∫ t, U.indicator K (s, t) ∂τ) + ∫ t, D.indicator K (s, t) ∂τ := by
    have hi : Integrable (fun t => K (s, t)) τ :=
      (Integrable.of_bound (μ := τ) ha.aestronglyMeasurable C (ae_of_all _ hb)).const_mul (a s)
    have hu : (fun t => U.indicator K (s, t)) = (Ioi s).indicator (fun t => K (s, t)) := rfl
    have hd : (fun t => D.indicator K (s, t)) = (Iio s).indicator (fun t => K (s, t)) := rfl
    rw [hu, hd, ← integral_add (hi.indicator measurableSet_Ioi) (hi.indicator measurableSet_Iio)]
    apply integral_congr_ae
    filter_upwards [discounted_time_ae_ne lam s] with t ht
    rcases lt_or_gt_of_ne ht with h | h
    · simp only [indicator_of_mem (show t ∈ Iio s from h),
        indicator_of_notMem (show t ∉ Ioi s from not_lt_of_ge h.le), zero_add]
    · simp only [indicator_of_mem (show t ∈ Ioi s from h),
        indicator_of_notMem (show t ∉ Iio s from not_lt_of_ge h.le), add_zero]
  have hswap : (∫ s, ∫ t, D.indicator K (s, t) ∂τ ∂τ) =
      ∫ s, ∫ t, U.indicator K (s, t) ∂τ ∂τ := by
    have hDi' : Integrable (Function.uncurry (fun s t => D.indicator K (s, t))) (τ.prod τ) :=
      hDi
    rw [integral_integral_swap hDi']
    refine integral_congr_ae (ae_of_all _ fun s => integral_congr_ae (ae_of_all _ fun t => ?_))
    change (U.indicator (fun p : ℝ × ℝ => K (p.2, p.1))) (s, t) = U.indicator K (s, t)
    congr 1
    funext p
    exact mul_comm _ _
  calc
    _ = ∫ p, K p ∂τ.prod τ := by
      rw [pow_two]
      exact (integral_prod_mul (μ := τ) (ν := τ) a a).symm
    _ = ∫ s, ∫ t, K (s, t) ∂τ ∂τ := integral_prod _ hK
    _ = 2 * (∫ s, ∫ t, U.indicator K (s, t) ∂τ ∂τ) := by
      simp_rw [hslice]
      rw [integral_add hUi.integral_prod_left hDi.integral_prod_left, hswap, two_mul]
    _ = _ := by
      congr 1
      refine integral_congr_ae (ae_of_all _ fun s => ?_)
      change (∫ t, (Ioi s).indicator (fun t => a s * a t) t ∂τ) = _
      rw [integral_indicator measurableSet_Ioi, integral_const_mul]

/-- Translating the later time to the origin factors its discount at the
earlier time. -/
theorem discounted_upper_integral (lam : PositiveShift) (a : ℝ → ℝ) {s : ℝ}
    (hs : 0 ≤ s) :
    (∫ t in Ioi s, a t ∂stationaryTimeMeasure lam) =
      Real.exp (-(lam : ℝ) * s) * ∫ t, a (s + t) ∂stationaryTimeMeasure lam := by
  let W (t : ℝ) := Real.exp (-(lam : ℝ) * t)
  rw [← integral_indicator measurableSet_Ioi, stationaryTime_integral, stationaryTime_integral]
  have he (t : ℝ) : W t * (Ioi s).indicator a t = (Ioi s).indicator (fun t => W t * a t) t := by
    by_cases h : t ∈ Ioi s
    · rw [indicator_of_mem h, indicator_of_mem h]
    · rw [indicator_of_notMem h, indicator_of_notMem h, mul_zero]
  change (∫ t in Ioi (0 : ℝ), W t * (Ioi s).indicator a t) =
    W s * ∫ t in Ioi (0 : ℝ), W t * a (s + t)
  simp_rw [he]
  rw [integral_indicator measurableSet_Ioi, Measure.restrict_restrict measurableSet_Ioi,
    inter_eq_left.mpr (Ioi_subset_Ioi hs)]
  have hemb : MeasurableEmbedding (fun t : ℝ => t + s) :=
    (Homeomorph.addRight s).isClosedEmbedding.measurableEmbedding
  have hmap := hemb.setIntegral_map (μ := (volume : Measure ℝ))
    (fun t => W t * a t) (Ioi s)
  rw [map_add_right_eq_self] at hmap
  rw [hmap]
  have hpre : (fun t : ℝ => t + s) ⁻¹' Ioi s = Ioi 0 := by
    ext t
    change s < t + s ↔ 0 < t
    simpa only [zero_add] using (add_lt_add_iff_right s : 0 + s < t + s ↔ 0 < t)
  rw [hpre, ← integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro t _
  change W (t + s) * a (t + s) = W s * (W t * a (s + t))
  rw [add_comm t s]
  simp only [W, mul_add, Real.exp_add, mul_assoc]

/-- The extra exponential weight doubles the time discount. -/
theorem integral_double_discount (lam : PositiveShift) (F : ℝ → ℝ) :
    (∫ s, Real.exp (-(lam : ℝ) * s) * F s ∂stationaryTimeMeasure lam) =
      ∫ s, F s ∂stationaryTimeMeasure ⟨2 * (lam : ℝ), mul_pos (by norm_num) lam.2⟩ := by
  rw [stationaryTime_integral, stationaryTime_integral]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro s _
  change Real.exp (-(lam : ℝ) * s) * (Real.exp (-(lam : ℝ) * s) * F s) =
    Real.exp (-(2 * (lam : ℝ)) * s) * F s
  rw [← mul_assoc, ← Real.exp_add]
  congr 2
  ring

end SpontaneousStochasticity.Deductions.Variance
