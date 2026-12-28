module

public import SpontaneousStochasticity.EuclideanProjection.Symbol
public import SpontaneousStochasticity.TranslationSpectral.Rescaling
public import SpontaneousStochasticity.TranslationSpectral.ShellResolution
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.AEMeasurable
import SpontaneousStochasticity.TranslationSpectral.ShellResolution
import Mathlib.MeasureTheory.Function.ConditionalExpectation.CondexpL2
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import SpontaneousStochasticity.Riesz.SpectralCommutation

/-! # The matrix multiplier of the stationary Riesz projection

The matrix entries use the landed Euclidean gradient symbol. In scalar
complex L² coordinates, the matrix calculus preserves the invariant
measurable subspaces and intertwines the shell dilations.
-/

public section

namespace SpontaneousStochasticity.Riesz

open MeasureTheory EuclideanProjection TranslationSpectral
open scoped ENNReal BigOperators

variable {d : ℕ} {gamma cstar : ℝ} {P : ProbabilityMeasure (ShellSequence d)}

/-- The entries of the Euclidean gradient symbol are Borel. -/
theorem measurable_euclideanGradientSymbol_entry (i j : Fin d) :
    Measurable (fun ξ : EuclideanSpace ℝ (Fin d) => euclideanGradientSymbol ξ i j) := by
  change Measurable (fun ξ : EuclideanSpace ℝ (Fin d) => ξ i * ξ j / ‖ξ‖ ^ 2)
  exact ((PiLp.continuous_apply 2 _ i).measurable.mul
    (PiLp.continuous_apply 2 _ j).measurable).div (continuous_norm.measurable.pow_const 2)

/-- The entries have modulus at most one, including at the zero frequency. -/
theorem norm_euclideanGradientSymbol_entry_le (i j : Fin d) (ξ : EuclideanSpace ℝ (Fin d)) :
    ‖euclideanGradientSymbol ξ i j‖ ≤ 1 := by
  by_cases hξ : ξ = 0
  · simp [hξ, euclideanGradientSymbol_zero]
  · have hn := norm_pos_iff.mpr hξ
    rw [euclideanGradientSymbol, norm_div, norm_mul, norm_pow, Real.norm_of_nonneg hn.le,
      div_le_iff₀ (sq_pos_of_pos hn), one_mul, sq]
    exact mul_le_mul (PiLp.norm_apply_le ξ i) (PiLp.norm_apply_le ξ j) (norm_nonneg _) hn.le

/-- The Euclidean gradient symbol is homogeneous of degree zero. -/
theorem euclideanGradientSymbol_smul (t : ℝ) (ht : t ≠ 0) (ξ : EuclideanSpace ℝ (Fin d)) :
    euclideanGradientSymbol (t • ξ) = euclideanGradientSymbol ξ := by
  ext i j
  by_cases hξ : ξ = 0
  · simp [hξ]
  · simp only [euclideanGradientSymbol, PiLp.smul_apply, smul_eq_mul, norm_smul,
      Real.norm_eq_abs, mul_pow, sq_abs]
    have hn : ‖ξ‖ ≠ 0 := norm_ne_zero_iff.mpr hξ
    field_simp

/-- Complex casting preserves measurability of each symbol entry. -/
theorem measurable_complexGradientSymbol_entry (i j : Fin d) :
    Measurable fun ξ : EuclideanSpace ℝ (Fin d) => (euclideanGradientSymbol ξ i j : ℂ) :=
  Complex.continuous_ofReal.measurable.comp (measurable_euclideanGradientSymbol_entry i j)

/-- The entrywise bound is unchanged after complex casting. -/
theorem norm_complexGradientSymbol_entry_le (i j : Fin d) (ξ : EuclideanSpace ℝ (Fin d)) :
    ‖(euclideanGradientSymbol ξ i j : ℂ)‖ ≤ 1 := by
  rw [Complex.norm_real]
  exact norm_euclideanGradientSymbol_entry_le i j ξ

/-- The bounded matrix multiplier in complex scalar L² coordinates. -/
@[expose] noncomputable def shellGradientMultiplier (hP : ShellLaw d gamma cstar P) :
    (Fin d → Lp ℂ 2 P.toMeasure) →ₗ[ℂ] (Fin d → Lp ℂ 2 P.toMeasure) :=
  LinearMap.pi fun i => ∑ j : Fin d,
    (unitaryBoundedMultiplier (shellEuclideanTranslation hP) (shellEuclideanTranslation_zero hP)
      (shellEuclideanTranslation_add hP) (continuous_shellEuclideanTranslation hP)
      (fun ξ => (euclideanGradientSymbol ξ i j : ℂ))
      (measurable_complexGradientSymbol_entry i j)
      (norm_complexGradientSymbol_entry_le i j)).toLinearMap.comp (LinearMap.proj j)

end SpontaneousStochasticity.Riesz
