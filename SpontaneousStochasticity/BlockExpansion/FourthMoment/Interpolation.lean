module

public import Mathlib.MeasureTheory.Function.LpSeminorm.Defs
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import SpontaneousStochasticity.BlockExpansion.FourthMoment.Gauge
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality

/-! # Truncation at a multiple of the fine fourth norm -/

public section

namespace SpontaneousStochasticity.BlockExpansion.FourthMoment

open MeasureTheory
open scoped ENNReal

/-- Young's inequality with weights three quarters and one quarter, raised
to the fourth power. -/
private theorem young_four {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    a ^ 3 * b ≤ ((3 * a + b) / 4) ^ 4 := by
  apply sub_nonneg.mp
  rw [show ((3 * a + b) / 4) ^ 4 - a ^ 3 * b =
    (a - b) ^ 2 * (81 * a ^ 2 + 14 * a * b + b ^ 2) / 256 by ring]
  positivity

private theorem fourth_bound {C r θ ε : ℝ} (hr : 0 ≤ r) (ht : 0 ≤ θ)
    (he : C ^ 3 * ε ≤ (1 / 16 : ℝ) ^ 4) :
    (C * r) ^ 3 * (C * θ + ε * r) ≤ (r / 8 + 54 * C ^ 4 * θ + r / 16) ^ 4 := by
  calc
    _ = (r / 6) ^ 3 * (6 ^ 3 * C ^ 4 * θ) + C ^ 3 * ε * r ^ 4 := by ring
    _ ≤ ((3 * (r / 6) + 6 ^ 3 * C ^ 4 * θ) / 4) ^ 4 + (1 / 16) ^ 4 * r ^ 4 :=
      add_le_add (young_four (by positivity) (by positivity))
        (mul_le_mul_of_nonneg_right he (by positivity))
    _ = (r / 8 + 54 * C ^ 4 * θ) ^ 4 + (r / 16) ^ 4 := by ring
    _ ≤ _ := pow_add_pow_le (by positivity) (by positivity) (by norm_num)

private theorem truncate_norm {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X : Ω → ℝ≥0∞} (hX : Measurable X) {a b t : ℝ} (ha : 0 ≤ a)
    (hint : (∫⁻ ω, X ω ∂μ) ≤ ENNReal.ofReal b) (hpow : a ^ 3 * b ≤ t ^ 4) (ht : 0 ≤ t) :
    eLpNorm (fun ω => min (X ω) (ENNReal.ofReal a)) 4 μ ≤ ENNReal.ofReal t := by
  let c := ENNReal.ofReal a
  have hv : (∫⁻ ω, min (X ω) c ^ 4 ∂μ) ≤ ENNReal.ofReal t ^ 4 := by
    calc
      _ ≤ ∫⁻ ω, c ^ 3 * X ω ∂μ := by
        apply lintegral_mono
        intro ω
        change min (X ω) c ^ (3 + 1) ≤ c ^ 3 * X ω
        rw [pow_succ]
        exact mul_le_mul' (pow_le_pow_left' (min_le_right (X ω) c) 3) (min_le_left (X ω) c)
      _ ≤ c ^ 3 * ENNReal.ofReal b := by
        rw [lintegral_const_mul _ hX]
        exact mul_le_mul_right hint _
      _ ≤ _ := by
        unfold c
        rw [← ENNReal.ofReal_pow ha, ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_pow ht]
        exact ENNReal.ofReal_le_ofReal hpow
  rw [norm_four (X := fun ω => min (X ω) (ENNReal.ofReal a)) (hX.min measurable_const)]
  refine (ENNReal.rpow_le_rpow hv (by norm_num : (0 : ℝ) ≤ 1 / 4)).trans_eq ?_
  rw [← ENNReal.rpow_natCast_mul]
  norm_num

/-- The first moment controls the truncated score. The two error terms
each cost at most one sixteenth of the fine fourth norm. -/
theorem interpolate_score {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X W : Ω → ℝ≥0∞} (hX : Measurable X)
    {C F r θ ε δ : ℝ} (hc : 0 ≤ C) (hf : F ≤ C)
    (hr : 0 ≤ r) (ht : 0 ≤ θ) (he : 0 ≤ ε)
    (hε : C ^ 3 * ε ≤ (1 / 16 : ℝ) ^ 4) (hδ : δ ≤ 1 / 16)
    (hint : (∫⁻ ω, X ω ∂μ) ≤ ENNReal.ofReal (F * θ) + ENNReal.ofReal ε * ENNReal.ofReal r)
    (hw : eLpNorm W 4 μ ≤ ENNReal.ofReal (δ * r))
    (hx : ∀ᵐ ω ∂μ, X ω ≤ ENNReal.ofReal (C * r) + W ω) :
    eLpNorm X 4 μ ≤ ENNReal.ofReal (54 * C ^ 4 * θ + r / 4) := by
  have hi : (∫⁻ ω, X ω ∂μ) ≤ ENNReal.ofReal (C * θ + ε * r) := by
    rw [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_mul he]
    exact hint.trans (add_le_add_left
      (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hf ht)) _)
  have hy := truncate_norm hX (mul_nonneg hc hr) hi
    (fourth_bound hr ht hε) (by positivity)
  let Y := fun ω => min (X ω) (ENNReal.ofReal (C * r))
  have hxy : eLpNorm X 4 μ ≤ eLpNorm (Y + W) 4 μ := by
    refine eLpNorm_mono_enorm_ae hX.aestronglyMeasurable ?_
    filter_upwards [hx] with ω hω
    change X ω ≤ min (X ω) (ENNReal.ofReal (C * r)) + W ω
    rw [← min_add_add_right]
    exact le_min le_self_add hω
  have hw' := hw.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hδ hr))
  refine (hxy.trans (eLpNorm_add_le (by norm_num))).trans ((add_le_add hy hw').trans_eq ?_)
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1
  ring

end SpontaneousStochasticity.BlockExpansion.FourthMoment
