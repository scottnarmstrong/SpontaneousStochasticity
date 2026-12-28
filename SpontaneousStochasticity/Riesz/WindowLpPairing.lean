module

public import SpontaneousStochasticity.Riesz.SpatialGradientEntry
public import SpontaneousStochasticity.Riesz.HorizontalProjection
public import SpontaneousStochasticity.Riesz.WindowLpNorm
import SpontaneousStochasticity.Riesz.WindowPairing

/-! # Transfer of the Euclidean bound to bounded stationary tests -/

public section

namespace SpontaneousStochasticity.Riesz

open MeasureTheory EuclideanProjection Homogenization Filter
open scoped ENNReal

variable {d : ℕ} {gamma cstar : ℝ} {P : ProbabilityMeasure (ShellSequence d)}

private theorem real_eLpNorm_le_mul {X E : Type*} [MeasurableSpace X] {μ : Measure X}
    [NormedAddCommGroup E] {f g : X → E} {p C : ℝ≥0∞}
    (h : eLpNorm f p μ ≤ C * eLpNorm g p μ) (hC : C ≠ ∞) (hg : MemLp g p μ) :
    lpNorm f p μ ≤ C.toReal * lpNorm g p μ := by
  change (eLpNorm f p μ).toReal ≤ C.toReal * (eLpNorm g p μ).toReal
  rw [← ENNReal.toReal_mul]
  exact ENNReal.toReal_mono (ENNReal.mul_ne_top hC hg.eLpNorm_ne_top) h

private theorem abs_inner_spatialLp_le (F G : SpatialVectorL2 d) {p q : ℝ}
    (hpq : p.HolderConjugate q)
    (hF : MemLp (⇑F) (ENNReal.ofReal p) volume) (hG : MemLp (⇑G) (ENNReal.ofReal q) volume) :
    |inner ℝ F G| ≤ lpNorm (⇑F) (ENNReal.ofReal p) volume * lpNorm (⇑G) (ENNReal.ofReal q) volume := by
  have : ENNReal.HolderConjugate (ENNReal.ofReal p) (ENNReal.ofReal q) :=
    ⟨by simpa only [inv_one] using hpq.inv_add_inv_ennreal⟩
  rw [L2.inner_def]
  calc
    _ ≤ ∫ x, ‖inner ℝ (F x) (G x)‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ x, ‖F x‖ * ‖G x‖ :=
      integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _)
        (hF.norm.integrable_mul hG.norm) (ae_of_all _ fun _ => norm_inner_le_norm _ _)
    _ ≤ _ := by
      rw [lpNorm_eq_integral_norm_rpow_toReal (ENNReal.ofReal_ne_zero_iff.mpr hpq.pos)
        ENNReal.ofReal_ne_top hF.aestronglyMeasurable,
        lpNorm_eq_integral_norm_rpow_toReal (ENNReal.ofReal_ne_zero_iff.mpr hpq.symm.pos)
          ENNReal.ofReal_ne_top hG.aestronglyMeasurable,
        ENNReal.toReal_ofReal hpq.nonneg, ENNReal.toReal_ofReal hpq.symm.nonneg, ← one_div, ← one_div]
      exact integral_mul_norm_le_Lp_mul_Lq hpq hF hG

end SpontaneousStochasticity.Riesz
