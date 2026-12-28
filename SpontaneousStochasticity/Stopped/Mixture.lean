module

public import SpontaneousStochasticity.Statements.Defs.IsStrongMarkovPathFamily
public import Mathlib.Probability.Kernel.Composition.IntegralCompProd
public import Mathlib.Probability.Kernel.MeasurableIntegral

/-! # Integration against a mixture of path laws -/

public section

namespace SpontaneousStochasticity.Stopped

open Homogenization MarkovProcess MeasureTheory ProbabilityTheory
open scoped NNReal

variable {d : ℕ}

/-- An integral against a finite measure mixed with the selected path family. -/
theorem stopped_integral_bind (L : Vec d → PathLaw d)
    (hL : Measurable (fun x => (L x).toMeasure)) (s : ℝ≥0)
    (μ : Measure (ContinuousPath (Vec d))) [IsFiniteMeasure μ]
    {F : ContinuousPath (Vec d) → ℝ} (hF : Measurable F) {b : ℝ} (hb : ∀ w, ‖F w‖ ≤ b) :
    (∫ w, F w ∂(μ.bind (fun w => (L (w s)).toMeasure))) =
      ∫ w, (∫ v, F v ∂(L (w s)).toMeasure) ∂μ := by
  let K : Kernel (ContinuousPath (Vec d)) (ContinuousPath (Vec d)) :=
    ⟨fun w => (L (w s)).toMeasure, hL.comp (ContinuousPath.measurable_coordinateProcess s)⟩
  let : IsMarkovKernel K := ⟨fun w => (L (w s)).2⟩
  have hI : Integrable F (K ∘ₘ μ) := Integrable.of_bound hF.aestronglyMeasurable b (ae_of_all _ hb)
  change (∫ w, F w ∂(K ∘ₘ μ)) = _
  rw [Measure.comp_eq_comp_const_apply] at hI ⊢
  exact (Kernel.integral_comp hI).trans (by simp only [Kernel.const_apply]; rfl)

end SpontaneousStochasticity.Stopped
