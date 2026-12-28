module

public import SpontaneousStochasticity.CoarseObservables.Model
public import Algsuperdiff.Section3.Observable.CutoffHomogenizationError
import SpontaneousStochasticity.Composite.CutoffDefectMoments
import SpontaneousStochasticity.Composite.MomentPower
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp

/-! # Uniform dependence on the moment order for the cutoff defect -/

public section

namespace SpontaneousStochasticity.BlockExpansion.CutoffFields

open MeasureTheory Algsuperdiff.Section3 CoarseObservables Composite

private theorem squared_bound {c C γ p : ℝ} (hc : 0 < c) (hC : 0 < C) (hγ : 0 < γ)
    (hp : 1 ≤ p) :
    C * (p * γ + p ^ 4 * Real.exp (-c / γ)) ≤
      (Real.sqrt (C * (1 + 1 / c)) * p ^ 2 * Real.sqrt γ) ^ 2 := by
  have hexp : Real.exp (-c / γ) ≤ γ / c := by
    rw [neg_div, Real.exp_neg, ← inv_div c γ, inv_le_inv₀ (Real.exp_pos _) (div_pos hc hγ)]
    exact (le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)
  have hp₄ : p ≤ p ^ 4 := by
    simpa only [pow_one] using pow_le_pow_right₀ hp (by norm_num : (1 : ℕ) ≤ 4)
  calc
    _ ≤ C * (p ^ 4 * γ + p ^ 4 * (γ / c)) := by
      exact mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_right hp₄ hγ.le)
        (mul_le_mul_of_nonneg_left hexp (by positivity))) hC.le
    _ = _ := by
      rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt hγ.le]
      ring

/-- At the cutoff scale the defect has order-p norm bounded by a constant
times p²√γ, with the disorder threshold independent of p. -/
theorem defect_moments (d : ℕ) (cstar : ℝ) (hcstar : 0 < cstar) :
    ∃ B g : ℝ, 0 < B ∧ 0 < g ∧
      ∀ γ : ℝ, 0 < γ → γ ≤ g →
        ∀ (P : ProbabilityMeasure (ShellSequence d)) (hP : ShellLaw d γ cstar P)
          (r : ℤ) (ν : Set.Ioi (0 : ℝ)) (p : ℝ), 1 ≤ p →
          let M := cutoffABKModel P hP ν
          let X := Observable.cutoffHomogenizationError M r ⟨1 / 64, by norm_num⟩
          eLpNorm X (ENNReal.ofReal p) (Cutoff.cutoffSampleLaw M).toMeasure ≤
            ENNReal.ofReal (B * p ^ 2 * Real.sqrt γ) := by
  obtain ⟨c, C, g, hc, hC, hg, _, hdef⟩ := cutoff_own_scale_defect_moments d cstar hcstar
  let B := Real.sqrt (C * (1 + 1 / c))
  have hB : 0 < B := by unfold B; positivity
  refine ⟨B, g, hB, hg, ?_⟩
  intro γ hγ hsmall P hP r ν p hp M X
  let μ := (Cutoff.cutoffSampleLaw M).toMeasure
  have hp₀ : 0 < p := zero_lt_one.trans_le hp
  have hm : Measurable X := Observable.measurable_cutoffHomogenizationError M r _
  have hx (ω : Cutoff.CutoffSample d) : 0 ≤ X ω :=
    Observable.cutoffHomogenizationError_nonneg M r _ ω
  have he := eLpNorm_norm_rpow (μ := μ) (p := ENNReal.ofReal p) X
    hm.aestronglyMeasurable (by norm_num : (0 : ℝ) < 2)
  simp_rw [Real.norm_eq_abs, abs_of_nonneg (hx _), Real.rpow_two, ENNReal.rpow_two] at he
  rw [← ENNReal.ofReal_mul hp₀.le] at he
  have hp₂ : p ≤ p * 2 := le_mul_of_one_le_right hp₀.le (by norm_num)
  refine (eLpNorm_le_eLpNorm_of_exponent_le (ENNReal.ofReal_le_ofReal hp₂)).trans ?_
  apply composite_enorm_le_of_sq_le
  rw [← he, ← ENNReal.ofReal_pow (by positivity)]
  exact (hdef γ hγ hsmall P hP r ν (1 / 64) p (by norm_num) (by norm_num) hp).trans
    (ENNReal.ofReal_le_ofReal (squared_bound hc hC hγ hp))

end SpontaneousStochasticity.BlockExpansion.CutoffFields
