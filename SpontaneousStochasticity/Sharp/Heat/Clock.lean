module

public import SpontaneousStochasticity.Sharp.Interfaces
import SpontaneousStochasticity.Sharp.Interfaces
import SpontaneousStochasticity.Sharp.Heat.Bounds
import SpontaneousStochasticity.Sharp.Heat.Generator
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Analysis.Normed.Operator.NormedSpace
import Mathlib.Analysis.Normed.Module.Multilinear.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension
import SpontaneousStochasticity.Sharp.Heat.Coordinates

import SpontaneousStochasticity.Sharp.Heat.Translation

/-! # Localized heat evolution in a scaled time variable -/

public section

namespace SpontaneousStochasticity.Sharp.Heat

open Homogenization Set

noncomputable section

variable {d : ℕ}

/-- The Laplacian is homogeneous under multiplication by a scalar. -/
theorem laplacian_const_mul (u : Vec d → ℝ) (hu : ContDiff ℝ (⊤ : ℕ∞) u)
    (a : ℝ) : euclideanCoordLaplacian (fun y => a * u y) =
      fun x => a * euclideanCoordLaplacian u x := by
  have h (v : Vec d → ℝ) (hv : ContDiff ℝ (⊤ : ℕ∞) v) (i : Fin d) :
      euclideanCoordDeriv i (fun y => a * v y) =
        fun x => a * euclideanCoordDeriv i v x := by
    funext x
    unfold euclideanCoordDeriv
    rw [((hv.differentiable (by simp) x).hasFDerivAt.const_mul a).fderiv]
    simp
  funext x
  unfold euclideanCoordLaplacian euclideanCoordSecondDeriv
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [h u hu]
  exact congrFun (h _ (contDiff_euclideanCoordDeriv hu i) i) x

/-- The localized heat evolution is jointly continuous after scaling the clock. -/
theorem continuous_localized_scaled_value (θ u : Vec d → ℝ)
    (hθ : Continuous θ) (hu : ContDiff ℝ (⊤ : ℕ∞) u)
    (hc : HasCompactSupport u) (a : ℝ) :
    Continuous (fun p : ℝ × Vec d => θ p.2 * heat (p.1 * a) u p.2) := by
  obtain ⟨B,hB⟩ := hu.continuous.bounded_above_of_compact_support hc
  have hclock : Continuous (fun p : ℝ × Vec d => (p.1 * a, p.2)) := by fun_prop
  exact (hθ.comp continuous_snd).mul ((continuous_heat u hu.continuous B hB).comp hclock)

end
end SpontaneousStochasticity.Sharp.Heat
