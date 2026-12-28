module

public import Homogenization.Sobolev.WeakDerivatives
public import Mathlib.Analysis.Convolution
import Mathlib.Analysis.Calculus.ContDiff.Convolution

/-! Move the derivative of a compact convolution kernel onto a weak derivative. -/

public section

namespace SpontaneousStochasticity.Yaglom

open Homogenization MeasureTheory Set
open scoped Convolution

variable {d : ℕ}

/-- A whole-space weak derivative can be differentiated through convolution by a compact test. -/
theorem yaglom_weakPartial_fderiv_convolution_apply {u g φ : Vec d → ℝ} {i : Fin d}
    (hu : LocallyIntegrable u volume) (hw : HasWeakPartialDerivOn univ i u g)
    (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hc : HasCompactSupport φ) (y : Vec d) :
    fderiv ℝ (u ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] φ) y (basisVec i) = (g ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] φ) y := by
  let ψ : Vec d → ℝ := fun x => φ (y - x)
  have hs : ContDiff ℝ (⊤ : ℕ∞) ψ := hφ.comp (contDiff_const.sub contDiff_id)
  let e : Vec d ≃ₜ Vec d := (Homeomorph.neg _).trans (Homeomorph.addLeft y)
  have hsc : HasCompactSupport ψ := hc.comp_homeomorph e
  have hder (x : Vec d) : fderiv ℝ ψ x (basisVec i) = -(fderiv ℝ φ (y - x) (basisVec i)) := by
    have h := (hφ.differentiable (by simp) (y - x)).hasFDerivAt.comp x
      ((hasFDerivAt_const y x).sub (hasFDerivAt_id x))
    change fderiv ℝ (φ ∘ (fun z => y - z)) x (basisVec i) = _
    rw [h.fderiv]
    simp
  have htest := hw ψ hs hsc (subset_univ _)
  simp only [Measure.restrict_univ, hder, mul_neg, integral_neg] at htest
  have hf := hc.hasFDerivAt_convolution_right (ContinuousLinearMap.mul ℝ ℝ) hu (hφ.of_le (by simp) : ContDiff ℝ 1 φ) y
  rw [hf.fderiv, convolution_precompR_apply (ContinuousLinearMap.mul ℝ ℝ) hu (hc.fderiv ℝ)
    (hφ.continuous_fderiv (by simp))]
  simpa only [convolution_def, ContinuousLinearMap.mul_apply'] using neg_injective htest

end SpontaneousStochasticity.Yaglom
