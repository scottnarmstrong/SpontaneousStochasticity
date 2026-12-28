module

public import SpontaneousStochasticity.Sharp.Interfaces
import SpontaneousStochasticity.Sharp.Heat.Product
import SpontaneousStochasticity.Brown.Generator
import MarkovProcess.Kernel.PositiveC0OperatorMeasure

/-! # Time derivatives of heat averages of compact smooth data -/

public section

namespace SpontaneousStochasticity.Sharp.Heat

open Homogenization MeasureTheory MarkovProcess Brown Set
open scoped NNReal

noncomputable section

variable {d : ℕ}

/-- The time derivative of the heat average of smooth compact data is the heat average of the Laplacian. -/
theorem heat_hasDerivWithinAt (f : Vec d → ℝ) (hf : ContDiff ℝ (⊤ : ℕ∞) f)
    (hc : HasCompactSupport f) (s : ℝ) (hs : 0 ≤ s) (x : Vec d) :
    HasDerivWithinAt (fun t => heat t f x) (heat s (euclideanCoordLaplacian f) x) (Ici 0) s := by
  let σ : Ioi (0 : ℝ) := ⟨1, by norm_num⟩
  let u : ZeroAtInftyContinuousMap (Vec d) ℝ := ⟨⟨f, hf.continuous⟩, hc.is_zero_at_infty⟩
  let S := (brownianHeat_isFeller (d := d) σ).c0Semigroup
  let v : S.generatorDomain := ⟨u, brownianHeat_mem_generatorDomain σ u hf hc⟩
  have huv (y : Vec d) : S.generator v y = euclideanCoordLaplacian f y := by
    change (brownianHeat_isFeller σ).c0Semigroup.generator v y = _
    rw [brownianHeat_generator_apply σ u hf hc]
    exact one_mul _
  have hheat (t : ℝ) : S t.toNNReal u x = heat t f x := by
    rw [heat_eq_kernel t f hf.continuous.measurable]
    rfl
  have hgen : S s.toNNReal (S.generator v) x = heat s (euclideanCoordLaplacian f) x := by
    rw [heat_eq_kernel s _ (contDiff_euclideanCoordLaplacian hf).continuous.measurable]
    change (∫ y, S.generator v y ∂brownianHeatSemigroup d σ s.toNNReal x) = _
    simp_rw [huv]
    rfl
  by_cases h : s = 0
  · subst s
    have horbit := S.hasDerivWithinAt_Ici v 0
    have he := (c0EvalCLM x).hasFDerivAt.comp_hasDerivWithinAt _ horbit
    change HasDerivWithinAt (fun t : ℝ => S t.toNNReal u x) (S 0 (S.generator v) x) (Ici 0) 0 at he
    rw [← hgen]
    simpa only [Real.toNNReal_zero, hheat] using he
  · have horbit := S.hasDerivAt_operator_toNNReal v (lt_of_le_of_ne hs (Ne.symm h))
    have he := (c0EvalCLM x).hasFDerivAt.comp_hasDerivAt _ horbit
    change HasDerivAt (fun t : ℝ => S t.toNNReal u x) (S s.toNNReal (S.generator v) x) s at he
    rw [← hgen]
    simpa only [hheat] using he.hasDerivWithinAt (s := Ici 0)

end
end SpontaneousStochasticity.Sharp.Heat
