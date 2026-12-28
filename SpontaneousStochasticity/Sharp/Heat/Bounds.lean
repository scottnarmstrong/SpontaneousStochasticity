module

public import SpontaneousStochasticity.Sharp.Interfaces
import SpontaneousStochasticity.Sharp.Interfaces
import Mathlib.Analysis.Normed.Operator.NormedSpace
import Mathlib.Analysis.Normed.Module.Multilinear.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension
import SpontaneousStochasticity.Sharp.Heat.Translation
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! # Uniform bounds for Gaussian averages and their spatial derivatives -/

public section

namespace SpontaneousStochasticity.Sharp.Heat

open Homogenization MeasureTheory ProbabilityTheory Set
open scoped NNReal

noncomputable section

variable {d : ℕ}

/-- Translation averages preserve uniform norm bounds. -/
theorem translation_average_norm_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (μ : Measure (Vec d)) [IsProbabilityMeasure μ] (f : Vec d → E) (x : Vec d)
    (B : ℝ) (hB : ∀ y, ‖f y‖ ≤ B) : ‖∫ y, f (x + y) ∂μ‖ ≤ B := by
  simpa using (norm_integral_le_of_norm_le_const (μ := μ)
    (f := fun y => f (x + y)) (ae_of_all _ fun y => hB _))

/-- The heat average preserves a uniform bound on the absolute value. -/
theorem heat_abs_le (s : ℝ) (f : Vec d → ℝ) (x : Vec d) (B : ℝ)
    (hB : ∀ y, |f y| ≤ B) : |heat s f x| ≤ B :=
  translation_average_norm_le _ f x B hB

/-- The first derivative of the heat average of bounded smooth data is the average of its first derivative. -/
theorem heat_fderiv (s : ℝ) (f : Vec d → ℝ) (hf : ContDiff ℝ 1 f)
    (B D : ℝ) (hB : ∀ x, ‖f x‖ ≤ B) (hD : ∀ x, ‖fderiv ℝ f x‖ ≤ D) (x : Vec d) :
    fderiv ℝ (heat s f) x = ∫ y, fderiv ℝ f (x + y)
      ∂Measure.pi (fun _ : Fin d => gaussianReal 0 (2 * s.toNNReal)) := by
  let μ : Measure (Vec d) := Measure.pi (fun _ : Fin d => gaussianReal 0 (2 * s.toNNReal))
  change fderiv ℝ (fun x => ∫ y, f (x + y) ∂μ) x = _
  exact (hasFDerivAt_translation_average μ f (fderiv ℝ f) hf.continuous
    (hf.continuous_fderiv (by simp)) (fun x => (hf.differentiable (by simp) x).hasFDerivAt)
      B D hB hD x).fderiv

/-- First coordinate derivatives commute with the heat average of compact smooth data. -/
theorem heat_coordDeriv (s : ℝ) (f : Vec d → ℝ) (hf : ContDiff ℝ (⊤ : ℕ∞) f)
    (hc : HasCompactSupport f) (i : Fin d) (x : Vec d) :
    euclideanCoordDeriv i (heat s f) x = heat s (euclideanCoordDeriv i f) x := by
  obtain ⟨B, hB⟩ := hf.continuous.bounded_above_of_compact_support hc
  have hcont : Continuous (fderiv ℝ f) := hf.continuous_fderiv (by simp)
  obtain ⟨D, hD⟩ := hcont.bounded_above_of_compact_support (hc.fderiv (𝕜 := ℝ))
  unfold euclideanCoordDeriv
  rw [heat_fderiv s f (hf.of_le (by simp)) B D hB hD x]
  let μ : Measure (Vec d) := Measure.pi (fun _ : Fin d => gaussianReal 0 (2 * s.toNNReal))
  have hI : Integrable (fun y => fderiv ℝ f (x + y)) μ :=
    Integrable.of_bound (hcont.comp (by fun_prop)).aestronglyMeasurable D (ae_of_all _ fun y => hD _)
  exact ContinuousLinearMap.integral_apply hI (basisVec i)

end
end SpontaneousStochasticity.Sharp.Heat
