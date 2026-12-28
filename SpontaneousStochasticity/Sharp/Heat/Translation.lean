module

public import SpontaneousStochasticity.Sharp.Interfaces
import SpontaneousStochasticity.Sharp.Heat.Product
import Mathlib.Analysis.Calculus.ParametricIntegral

/-! # Differentiation of Gaussian translation averages -/

public section

namespace SpontaneousStochasticity.Sharp.Heat

open Homogenization MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal Topology

noncomputable section

variable {d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Translation averages with a fixed Gaussian vector are jointly continuous for bounded continuous data. -/
theorem continuous_standard_average (f : Vec d → E) (hf : Continuous f)
    (B : ℝ) (hB : ∀ x, ‖f x‖ ≤ B) :
    Continuous (fun p : ℝ × Vec d => ∫ y, f (p.2 + Real.sqrt (2 * p.1.toNNReal : NNReal) • y)
      ∂Measure.pi (fun _ : Fin d => gaussianReal 0 1)) := by
  apply continuous_of_dominated (bound := fun _ => B)
  · intro p
    exact (hf.comp (by fun_prop)).aestronglyMeasurable
  · intro p
    exact ae_of_all _ fun y => hB _
  · exact integrable_const B
  · exact ae_of_all _ fun y => hf.comp (by fun_prop)

/-- Heat averages of bounded continuous functions are jointly continuous, including at time zero. -/
theorem continuous_heat (f : Vec d → ℝ) (hf : Continuous f) (B : ℝ)
    (hB : ∀ x, ‖f x‖ ≤ B) : Continuous (Function.uncurry (fun s => heat s f)) := by
  convert continuous_standard_average f hf B hB using 1
  funext p
  exact heat_eq_standard p.1 f hf.measurable p.2

/-- A spatial derivative passes through a translation average when the datum and its derivative are bounded. -/
theorem hasFDerivAt_translation_average (μ : Measure (Vec d)) [IsFiniteMeasure μ]
    (f : Vec d → E) (f' : Vec d → Vec d →L[ℝ] E)
    (hf : Continuous f) (hf' : Continuous f') (hd : ∀ x, HasFDerivAt f (f' x) x)
    (B D : ℝ) (hB : ∀ x, ‖f x‖ ≤ B) (hD : ∀ x, ‖f' x‖ ≤ D) (x : Vec d) :
    HasFDerivAt (fun x => ∫ y, f (x + y) ∂μ) (∫ y, f' (x + y) ∂μ) x := by
  refine hasFDerivAt_integral_of_dominated_of_fderiv_le (𝕜 := ℝ) (μ := μ)
    (F := fun x y => f (x + y)) (F' := fun x y => f' (x + y)) (s := univ)
    (bound := fun _ => D) univ_mem ?_ ?_ ?_ ?_ (integrable_const (μ := μ) D) ?_
  · exact Eventually.of_forall fun x => (hf.comp (by fun_prop)).aestronglyMeasurable
  · exact Integrable.of_bound (hf.comp (by fun_prop)).aestronglyMeasurable B
      (ae_of_all _ fun y => hB _)
  · exact (hf'.comp (by fun_prop)).aestronglyMeasurable
  · exact ae_of_all _ fun y x _ => hD _
  · exact ae_of_all _ fun y x _ => by
      have h := (hd (x + y)).comp x ((hasFDerivAt_id x).add_const y)
      rw [ContinuousLinearMap.comp_id] at h
      exact h

end
end SpontaneousStochasticity.Sharp.Heat
