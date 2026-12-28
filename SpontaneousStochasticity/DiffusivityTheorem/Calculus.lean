module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! # Integrating a power bound at a right endpoint of convergence -/

public section

namespace SpontaneousStochasticity.DiffusivityTheorem

open Filter MeasureTheory Set
open scoped Topology

/-- A power bound with positive exponent gives interval integrability of the
derivative down to zero. -/
theorem intervalIntegrable_deriv_of_power_bound {f : ℝ → ℝ} {D B k : ℝ}
    (hD : 0 ≤ D) (hk : 0 < k)
    (hbound : ∀ x ∈ Ioc 0 D, |deriv f x| ≤ B * x ^ (k - 1)) :
    IntervalIntegrable (deriv f) volume 0 D := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hD]
  have hmajor : IntervalIntegrable (fun x : ℝ => B * x ^ (k - 1)) volume 0 D :=
    (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := D)
      (by linarith only [hk])).const_mul B
  exact hmajor.1.mono' (measurable_deriv f).aestronglyMeasurable
    ((ae_restrict_iff' measurableSet_Ioc).2 (Eventually.of_forall hbound))

/-- The fundamental theorem of calculus on a compact positive interval bounds
the difference by the increment of the integrated power. -/
theorem abs_sub_le_power_increment {f : ℝ → ℝ} {D B k a b : ℝ}
    (hk : 0 < k) (ha : 0 < a) (hab : a ≤ b) (hb : b ≤ D)
    (hdiff : ∀ x ∈ Ioi 0, DifferentiableAt ℝ f x)
    (hbound : ∀ x ∈ Ioc 0 D, |deriv f x| ≤ B * x ^ (k - 1)) :
    |f b - f a| ≤ B / k * (b ^ k - a ^ k) := by
  have hint := intervalIntegrable_deriv_of_power_bound (ha.le.trans (hab.trans hb)) hk hbound
  have hint' : IntervalIntegrable (deriv f) volume a b := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
    exact hint.1.mono_set (Ioc_subset_Ioc_left ha.le |>.trans (Ioc_subset_Ioc_right hb))
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := f) (f' := deriv f) (a := a) (b := b) (by
      rw [uIcc_of_le hab]
      exact fun x hx => (hdiff x (ha.trans_le hx.1)).hasDerivAt) hint'
  have hk' : -1 < k - 1 := by linarith only [hk]
  have hmajor := (intervalIntegral.intervalIntegrable_rpow' (a := a) (b := b) hk').const_mul B
  calc
    |f b - f a| = ‖∫ x in a..b, deriv f x‖ := by rw [Real.norm_eq_abs, hftc]
    _ ≤ ∫ x in a..b, B * x ^ (k - 1) :=
      intervalIntegral.norm_integral_le_of_norm_le hab
        (Eventually.of_forall fun x hx => hbound x ⟨ha.trans hx.1, hx.2.trans hb⟩) hmajor
    _ = B / k * (b ^ k - a ^ k) := by
      rw [intervalIntegral.integral_const_mul, integral_rpow (Or.inl hk'),
        sub_add_cancel]
      ring

/-- Integrating the power bound makes the diffusivity a Cauchy family at zero
and bounds its discrepancy from the right limit. -/
theorem exists_rightLimit_of_deriv_power_bound {f : ℝ → ℝ} {D B k : ℝ}
    (hD : 0 < D) (hB : 0 ≤ B) (hk : 0 < k)
    (hdiff : ∀ x ∈ Ioi 0, DifferentiableAt ℝ f x)
    (hbound : ∀ x ∈ Ioc 0 D, |deriv f x| ≤ B * x ^ (k - 1)) :
    ∃ s : ℝ, Tendsto f (𝓝[>] 0) (𝓝 s) ∧
      ∀ x ∈ Ioc 0 D, |f x - s| ≤ B / k * x ^ k := by
  have hsmall : ∀ᶠ x in 𝓝[>] (0 : ℝ), x ∈ Ioc 0 D :=
    (eventually_mem_nhdsWithin.and ((eventually_lt_nhds hD).filter_mono nhdsWithin_le_nhds)).mono
      fun _ hx => ⟨hx.1, hx.2.le⟩
  have hpow : Tendsto (fun x : ℝ => B / k * x ^ k) (𝓝[>] 0) (𝓝 0) := by
    simpa only [Real.zero_rpow hk.ne', mul_zero] using
      ((Real.continuousAt_rpow_const 0 k (Or.inr hk.le)).tendsto.mono_left
        nhdsWithin_le_nhds |>.const_mul (B / k))
  have hc : Cauchy (map f (𝓝[>] 0)) := by
    rw [Metric.cauchy_iff]
    refine ⟨inferInstance, fun ε hε => ?_⟩
    have hεpow : ∀ᶠ x in 𝓝[>] (0 : ℝ), B / k * x ^ k < ε := hpow.eventually_lt_const hε
    refine ⟨f '' {x ∈ Ioc 0 D | B / k * x ^ k < ε}, ?_, ?_⟩
    · exact mem_map.mpr ((hsmall.and hεpow).mono (fun x hx => mem_image_of_mem f hx))
    · rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
      have hinc (x y : ℝ) (hx : x ∈ Ioc 0 D) (hy : y ∈ Ioc 0 D) (hxy : x ≤ y) :
          dist (f x) (f y) ≤ B / k * y ^ k := by
        rw [dist_comm, Real.dist_eq]
        exact (abs_sub_le_power_increment hk hx.1 hxy hy.2 hdiff hbound).trans
          (mul_le_mul_of_nonneg_left (sub_le_self _ (Real.rpow_nonneg hx.1.le _))
            (div_nonneg hB hk.le))
      rcases le_total a b with hab | hba
      · exact (hinc a b ha.1 hb.1 hab).trans_lt hb.2
      · rw [dist_comm]
        exact (hinc b a hb.1 ha.1 hba).trans_lt ha.2
  obtain ⟨s, hs⟩ := cauchy_map_iff_exists_tendsto.mp hc
  refine ⟨s, hs, fun x hx => ?_⟩
  apply le_of_tendsto ((tendsto_const_nhds.sub hs).abs)
  filter_upwards [hsmall, (eventually_lt_nhds hx.1).filter_mono nhdsWithin_le_nhds] with y hy hyx
  exact (abs_sub_le_power_increment hk hy.1 hyx.le hx.2 hdiff hbound).trans
    (mul_le_mul_of_nonneg_left (sub_le_self _ (Real.rpow_nonneg hy.1.le _))
      (div_nonneg hB hk.le))

end SpontaneousStochasticity.DiffusivityTheorem
