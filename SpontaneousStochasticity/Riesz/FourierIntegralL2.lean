module

public import Mathlib.Analysis.Fourier.LpSpace
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff

/-! # Agreement of the integral and Hilbert-space Fourier transforms -/

public section

namespace SpontaneousStochasticity.Riesz

open MeasureTheory
open scoped FourierTransform ENNReal SchwartzMap TemperedDistribution

variable {E H : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- On the intersection of L¹ and L², the Plancherel transform has the
Bochner Fourier integral as a representative. -/
theorem ae_fourier_memLp_two_of_integrable {f : E → H}
    (h₁ : Integrable f) (h₂ : MemLp f 2 volume) :
    ((𝓕 (h₂.toLp f) : Lp H 2 (volume : Measure E)) : E → H) =ᵐ[volume] 𝓕 f := by
  have hc : Continuous (𝓕 f) :=
    VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar continuous_inner h₁
  apply ae_eq_of_integral_contDiff_smul_eq
    ((Lp.memLp (𝓕 (h₂.toLp f))).locallyIntegrable one_le_two) hc.locallyIntegrable
  intro g hgc hgs
  let φ : 𝓢(E, ℂ) := (hgs.mono (by
    intro x hx
    change (g x : ℂ) ≠ 0 at hx
    exact fun h => hx (by simp [h]))).toSchwartzMap (Complex.ofRealCLM.contDiff.comp hgc)
  have hφ (x : E) : φ x = (g x : ℂ) := rfl
  have hdist := congrArg (fun T : 𝓢'(E, H) => T φ)
    (Lp.fourier_toTemperedDistribution_eq (h₂.toLp f))
  simp only [TemperedDistribution.fourier_apply, Lp.toTemperedDistribution_apply] at hdist
  have hswap : (∫ x, (𝓕 φ) x • f x) = ∫ x, φ x • (𝓕 f) x := by
    simpa using! VectorFourier.integral_fourierIntegral_smul_eq_flip (μ := volume) (ν := volume) (L := innerₗ E)
      Real.continuous_fourierChar continuous_inner φ.integrable h₁
  calc
    _ = ∫ x, φ x • ((𝓕 (h₂.toLp f) : Lp H 2 (volume : Measure E)) : E → H) x := by
      apply integral_congr_ae
      refine ae_of_all _ fun x => ?_
      dsimp only
      rw [hφ]
      exact RCLike.real_smul_eq_coe_smul (K := ℂ) _ _
    _ = ∫ x, (𝓕 φ) x • (h₂.toLp f) x := hdist.symm
    _ = ∫ x, (𝓕 φ) x • f x := integral_congr_ae
      (h₂.coeFn_toLp.mono fun x hx => congrArg (fun v : H => (𝓕 φ) x • v) hx)
    _ = ∫ x, φ x • (𝓕 f) x := hswap
    _ = _ := integral_congr_ae (ae_of_all _ fun x => by
      dsimp only
      rw [hφ]
      exact (RCLike.real_smul_eq_coe_smul (K := ℂ) _ _).symm)

end SpontaneousStochasticity.Riesz
