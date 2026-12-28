module

public import SpontaneousStochasticity.Sharp.Interfaces
import SpontaneousStochasticity.Sharp.Interfaces
import SpontaneousStochasticity.Sharp.Heat.Translation
import Mathlib.Analysis.Normed.Operator.NormedSpace
import Mathlib.Analysis.Normed.Module.Multilinear.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! # Coordinate differentiation of spatial averages -/

public section

namespace SpontaneousStochasticity.Sharp.Heat

open Homogenization MeasureTheory ProbabilityTheory Set
open scoped NNReal

noncomputable section

variable {d : ℕ}

/-- A pure second coordinate derivative is the Hessian on two copies of a coordinate vector. -/
theorem coordSecond_eq_iterated (f : Vec d → ℝ) (hf : ContDiff ℝ (⊤ : ℕ∞) f)
    (i : Fin d) (x : Vec d) :
    euclideanCoordSecondDeriv i i f x = iteratedFDeriv ℝ 2 f x (fun _ => basisVec i) := by
  rw [iteratedFDeriv_two_apply]
  unfold euclideanCoordSecondDeriv euclideanCoordDeriv
  have hd : DifferentiableAt ℝ (fderiv ℝ f) x :=
    (hf.fderiv_right (by simp : (1 : WithTop ℕ∞) + 1 ≤ ↑(⊤ : ℕ∞))).differentiable (by simp) x
  rw [fderiv_clm_apply hd (differentiableAt_const _)]
  simp

end
end SpontaneousStochasticity.Sharp.Heat
