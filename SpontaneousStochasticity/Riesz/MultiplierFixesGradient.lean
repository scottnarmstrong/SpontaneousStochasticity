module

public import SpontaneousStochasticity.Riesz.MatrixMultiplier
public import Mathlib.Analysis.Calculus.Deriv.Basic
import SpontaneousStochasticity.Riesz.CyclicMultiplier
import SpontaneousStochasticity.TranslationSpectral.ShellConsequences

/-! # The matrix multiplier fixes strong stationary gradients -/

public section

namespace SpontaneousStochasticity.Riesz

open MeasureTheory EuclideanProjection TranslationSpectral
open scoped ENNReal

variable {d : ℕ} {gamma cstar : ℝ} {P : ProbabilityMeasure (ShellSequence d)}

private theorem gradientSymbol_mul_frequency (i : Fin d) (ξ : EuclideanSpace ℝ (Fin d)) :
    (∑ j, (euclideanGradientSymbol ξ i j : ℂ) * ((ξ j : ℂ) * Complex.I)) =
      (ξ i : ℂ) * Complex.I := by
  by_cases hz : ξ = 0
  · subst ξ
    simp [euclideanGradientSymbol_zero]
  · have hn : (↑(‖ξ‖ ^ 2) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (pow_ne_zero _ (norm_ne_zero_iff.mpr hz))
    have hterm (j : Fin d) :
        (euclideanGradientSymbol ξ i j : ℂ) * ((ξ j : ℂ) * Complex.I) =
          (((ξ i : ℂ) * Complex.I) / (↑(‖ξ‖ ^ 2) : ℂ)) * (ξ j : ℂ) ^ 2 := by
      simp only [euclideanGradientSymbol, Complex.ofReal_div, Complex.ofReal_mul]
      ring
    simp_rw [hterm]
    rw [← Finset.mul_sum]
    have hsq : (∑ j : Fin d, (ξ j : ℂ) ^ 2) = (↑(‖ξ‖ ^ 2) : ℂ) := by
      exact_mod_cast (EuclideanSpace.real_norm_sq_eq ξ).symm
    rw [hsq, div_mul_cancel₀ _ hn]

/-- Every full strong gradient in complex scalar coordinates is fixed by
the stationary projection symbol. -/
theorem shellGradientMultiplier_eq_of_hasDerivAt (hP : ShellLaw d gamma cstar P)
    (g : Lp ℂ 2 P.toMeasure) (v : Fin d → Lp ℂ 2 P.toMeasure)
    (hv : ∀ i, HasDerivAt (fun t : ℝ =>
      shellEuclideanTranslation hP (t • EuclideanSpace.single i (1 : ℝ)) g) (v i) 0) :
    shellGradientMultiplier hP v = v := by
  let μ : Measure (EuclideanSpace ℝ (Fin d)) := shellSpectralMeasure hP g
  let b (i : Fin d) (ξ : EuclideanSpace ℝ (Fin d)) := (ξ i : ℂ) * Complex.I
  let a (i j : Fin d) (ξ : EuclideanSpace ℝ (Fin d)) := (euclideanGradientSymbol ξ i j : ℂ)
  have he (i : Fin d) : ∃ h : MemLp (b i) 2 μ, v i = shellSpectralApply hP g _ h := by
    refine shellSpectralApply_generator hP i g (v i) ?_
    simpa only [zero_add, zero_smul, shellEuclideanTranslation_zero] using
      (hasDerivAt_iff_tendsto_slope_zero.mp (hv i))
  choose hb hve using he
  funext i
  simp only [shellGradientMultiplier, LinearMap.pi_apply, LinearMap.sum_apply,
    LinearMap.comp_apply, ContinuousLinearMap.coe_coe, LinearMap.proj_apply]
  have hab (j : Fin d) : MemLp (fun ξ => a i j ξ * b j ξ) 2 μ :=
    (ContinuousLinearMap.mul ℂ ℂ).memLp_of_bilin 2
      (memLp_top_of_bound (measurable_complexGradientSymbol_entry i j).aestronglyMeasurable
        1 (ae_of_all _ (norm_complexGradientSymbol_entry_le i j))) (hb j)
  have hcomp (j : Fin d) :
      unitaryBoundedMultiplier (shellEuclideanTranslation hP) (shellEuclideanTranslation_zero hP)
        (shellEuclideanTranslation_add hP) (continuous_shellEuclideanTranslation hP) (a i j)
        (measurable_complexGradientSymbol_entry i j) (norm_complexGradientSymbol_entry_le i j)
        (v j) = shellSpectralApply hP g _ (hab j) := by
    rw [hve j]
    exact unitaryBoundedMultiplier_spectralApply (shellEuclideanTranslation hP)
      (shellEuclideanTranslation_zero hP) (shellEuclideanTranslation_add hP)
      (continuous_shellEuclideanTranslation hP) g (a i j) (b j)
      (measurable_complexGradientSymbol_entry i j) (norm_complexGradientSymbol_entry_le i j)
      (hb j) (hab j)
  change (∑ j : Fin d, unitaryBoundedMultiplier (shellEuclideanTranslation hP)
    (shellEuclideanTranslation_zero hP) (shellEuclideanTranslation_add hP)
    (continuous_shellEuclideanTranslation hP) (a i j)
    (measurable_complexGradientSymbol_entry i j) (norm_complexGradientSymbol_entry_le i j)
    (v j)) = v i
  simp_rw [hcomp]
  rw [hve i]
  simp only [shellSpectralApply, unitarySpectralApply, ← map_sum]
  congr 1
  change (∑ j : Fin d, (hab j).toLp _) = (hb i).toLp _
  apply Lp.ext
  filter_upwards [Lp.coeFn_finsetSum (s := Finset.univ) (fun j => (hab j).toLp _),
    ae_all_iff.2 (fun j => (hab j).coeFn_toLp), (hb i).coeFn_toLp] with ξ h₁ h₂ h₃
  refine h₁.trans (Eq.trans ?_ h₃.symm)
  rw [Finset.sum_apply]
  simp only [h₂]
  exact gradientSymbol_mul_frequency i ξ

end SpontaneousStochasticity.Riesz
