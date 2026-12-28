module

public import SpontaneousStochasticity.TranslationSpectral.ShellConsequences
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! # Strong differentiation of square-integrable observations

A local square-integrable derivative bound upgrades a pointwise derivative
to a strong derivative of the corresponding translated random variable.
-/

public section

namespace SpontaneousStochasticity.Sharp.Spectrum

open MeasureTheory Filter Homogenization TranslationSpectral
open Algsuperdiff.Frozen.Assumptions
open scoped ENNReal Topology

noncomputable section

variable {d : ℕ} {γ cstar : ℝ} {P : ProbabilityMeasure (ShellSequence d)}

private theorem lp_norm_sq (g : Lp ℂ 2 P.toMeasure) :
    ‖g‖ ^ 2 = ∫ j, ‖g j‖ ^ 2 ∂P.toMeasure := by
  apply Complex.ofReal_injective
  have hg : (↑(‖g‖ ^ 2) : ℂ) = inner ℂ g g :=
    (Complex.ofReal_pow ‖g‖ 2).trans (inner_self_eq_norm_sq_to_K (𝕜 := ℂ) g).symm
  rw [hg, L2.inner_def, ← integral_complex_ofReal]
  exact integral_congr_ae (ae_of_all _ fun j =>
    (inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (g j)).trans (Complex.ofReal_pow ‖g j‖ 2).symm)

/-- Pointwise differentiability with a locally uniform square-integrable bound
on the derivative implies differentiation in the Hilbert space of observations. -/
theorem tendsto_shell_difference_quotient
    (hP : ShellLaw d γ cstar P) (i : Fin d)
    (F B : Lp ℂ 2 P.toMeasure)
    (f f' : ShellSequence d → ℝ → ℂ) (M : ShellSequence d → ℝ)
    (hM : Integrable (fun j => M j ^ 2) P.toMeasure)
    (hder : ∀ j t, HasDerivAt (f j) (f' j t) t)
    (hbound : ∀ j t, t ∈ Set.Ioo (-(1/2 : ℝ)) (1/2) → ‖f' j t‖ ≤ M j)
    (hf : ∀ t, (shellEuclideanTranslation hP (t • EuclideanSpace.single i (1 : ℝ)) F :
        ShellSequence d → ℂ) =ᵐ[P.toMeasure] fun j => f j t)
    (hb : (B : ShellSequence d → ℂ) =ᵐ[P.toMeasure] fun j => f' j 0) :
    Tendsto (fun t : ℝ => t⁻¹ •
      (shellEuclideanTranslation hP (t • EuclideanSpace.single i (1 : ℝ)) F - F))
      (𝓝[≠] 0) (𝓝 B) := by
  let Q : ℝ → Lp ℂ 2 P.toMeasure := fun t => t⁻¹ •
    (shellEuclideanTranslation hP (t • EuclideanSpace.single i (1 : ℝ)) F - F) - B
  let q : ℝ → ShellSequence d → ℂ := fun t j => t⁻¹ • (f j t - f j 0) - f' j 0
  have hf0 : (F : ShellSequence d → ℂ) =ᵐ[P.toMeasure] fun j => f j 0 := by
    simpa only [zero_smul, shellEuclideanTranslation_zero] using hf 0
  have hQ (t : ℝ) : (Q t : ShellSequence d → ℂ) =ᵐ[P.toMeasure] q t := by
    filter_upwards [Lp.coeFn_sub (t⁻¹ •
      (shellEuclideanTranslation hP (t • EuclideanSpace.single i (1 : ℝ)) F - F)) B,
      Lp.coeFn_smul t⁻¹
        (shellEuclideanTranslation hP (t • EuclideanSpace.single i (1 : ℝ)) F - F),
      Lp.coeFn_sub (shellEuclideanTranslation hP (t • EuclideanSpace.single i (1 : ℝ)) F) F,
      hf t, hf0, hb] with j h₁ h₂ h₃ h₄ h₅ h₆
    rw [h₁, Pi.sub_apply, h₂, Pi.smul_apply, h₃, Pi.sub_apply, h₄, h₅, h₆]
  have hnorm (t : ℝ) : ‖Q t‖ ^ 2 = ∫ j, ‖q t j‖ ^ 2 ∂P.toMeasure :=
    (lp_norm_sq (Q t)).trans (integral_congr_ae ((hQ t).mono
      fun _ h => congrArg (fun z : ℂ => ‖z‖ ^ 2) h))
  have hzero : (0 : ℝ) ∈ Set.Ioo (-(1/2 : ℝ)) (1/2) := by norm_num
  have hdom (j : ShellSequence d) (t : ℝ)
      (ht : t ∈ Set.Ioo (-(1/2 : ℝ)) (1/2)) :
      ‖q t j‖ ^ 2 ≤ 4 * M j ^ 2 := by
    have hm : 0 ≤ M j := (norm_nonneg _).trans (hbound j 0 hzero)
    have hdiff : ‖f j t - f j 0‖ ≤ M j * ‖t‖ := by
      simpa only [sub_zero] using
        (convex_Ioo (-(1/2 : ℝ)) (1/2)).norm_image_sub_le_of_norm_hasDerivWithin_le
          (fun u _ => (hder j u).hasDerivWithinAt) (hbound j) hzero ht
    have hs : ‖t⁻¹ • (f j t - f j 0)‖ ≤ M j := by
      by_cases hz : t = 0
      · simp [hz, hm]
      rw [norm_smul, norm_inv]
      calc
        _ ≤ ‖t‖⁻¹ * (M j * ‖t‖) :=
          mul_le_mul_of_nonneg_left hdiff (by positivity)
        _ = M j := by
          rw [mul_left_comm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hz), mul_one]
    have hq : ‖q t j‖ ≤ M j + M j :=
      (norm_sub_le _ _).trans (add_le_add hs (hbound j 0 hzero))
    calc
      _ ≤ (M j + M j) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hq _
      _ = _ := by ring
  have hlim : Tendsto (fun t => ‖Q t‖ ^ 2) (𝓝[≠] 0) (𝓝 0) := by
    simp_rw [hnorm]
    have hz : (∫ _ : ShellSequence d, (0 : ℝ) ∂P.toMeasure) = 0 := integral_zero _ _
    nth_rw 3 [← hz]
    apply tendsto_integral_filter_of_dominated_convergence (fun j => 4 * M j ^ 2)
    · exact .of_forall fun t => ((Lp.aestronglyMeasurable (Q t)).congr (hQ t)).norm.pow _
    · have hnear : ∀ᶠ t : ℝ in 𝓝[≠] 0, t ∈ Set.Ioo (-(1/2 : ℝ)) (1/2) :=
        nhdsWithin_le_nhds (Ioo_mem_nhds hzero.1 hzero.2)
      exact hnear.mono fun t ht => ae_of_all _ fun j =>
        (Real.norm_of_nonneg (sq_nonneg ‖q t j‖)).trans_le (hdom j t ht)
    · exact hM.const_mul 4
    · refine ae_of_all _ fun j => ?_
      have ht := ((hder j 0).tendsto_slope_zero).sub_const (f' j 0)
      simpa only [q, zero_add, sub_self, norm_zero, zero_pow two_ne_zero] using ht.norm.pow 2
  have hQlim : Tendsto Q (𝓝[≠] 0) (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    simpa only [Function.comp_def, Real.sqrt_zero, Real.sqrt_sq_eq_abs,
      abs_of_nonneg (norm_nonneg _)] using (Real.continuous_sqrt.tendsto 0).comp hlim
  have ht := hQlim.add_const B
  simpa only [Q, sub_add_cancel, zero_add] using ht

end
end SpontaneousStochasticity.Sharp.Spectrum
