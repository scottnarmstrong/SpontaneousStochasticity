module

public import SpontaneousStochasticity.Sharp.Interfaces
public import SpontaneousStochasticity.Brown.Heat

/-! # Gaussian representation of heat averages -/

public section

namespace SpontaneousStochasticity.Sharp.Heat

open Homogenization MeasureTheory ProbabilityTheory MarkovProcess Brown Set
open scoped NNReal

noncomputable section

variable {d : ℕ}

/-- The transition law of the heat average is a translate of its centered law. -/
theorem heat_translate_measure (s : ℝ) (x : Vec d) :
    (Measure.pi (fun _ : Fin d => gaussianReal 0 (2 * s.toNNReal))).map
      (fun y : Vec d => x + y) =
    Measure.pi (fun i => gaussianReal (x i) (2 * s.toNNReal)) := by
  change (Measure.pi (fun _ : Fin d => gaussianReal 0 (2 * s.toNNReal))).map
    (fun y i => x i + y i) = _
  have hm (i : Fin d) : Measurable (fun y : ℝ => x i + y) := measurable_const.add measurable_id
  have (i : Fin d) : IsProbabilityMeasure
      ((gaussianReal 0 (2 * s.toNNReal)).map (fun y : ℝ => x i + y)) :=
    (Measure.isProbabilityMeasure_map_iff (hm i).aemeasurable).2 inferInstance
  rw [Measure.pi_map_pi (fun i => (hm i).aemeasurable)]
  simp_rw [← gaussianReal_eq_map_const_add]

/-- The whole-space average agrees with the product heat transition kernel. -/
theorem heat_eq_kernel (s : ℝ) (f : Vec d → ℝ) (hf : Measurable f) (x : Vec d) :
    heat s f x = ∫ y, f y ∂brownianHeatSemigroup d ⟨1, by norm_num⟩ s.toNNReal x := by
  rw [brownianHeatSemigroup_apply]
  simp only [brownianVarianceRate, mul_one]
  change heat s f x = ∫ y, f y ∂Measure.pi (fun i => gaussianReal (x i) (2 * s.toNNReal))
  rw [← heat_translate_measure]
  exact (integral_map (by fun_prop : Measurable (fun y : Vec d => x + y)).aemeasurable
    hf.aestronglyMeasurable).symm

/-- A fixed standard normal vector represents heat at every nonnegative time. -/
theorem heat_eq_standard (s : ℝ) (f : Vec d → ℝ) (hf : Measurable f) (x : Vec d) :
    heat s f x = ∫ y, f (x + Real.sqrt (2 * s.toNNReal : NNReal) • y)
      ∂Measure.pi (fun _ : Fin d => gaussianReal 0 1) := by
  rw [heat_eq_kernel s f hf, brownianHeatSemigroup_apply_map]
  have hrate : brownianVarianceRate ⟨1, by norm_num⟩ = 2 := by
    apply Subtype.ext
    norm_num [brownianVarianceRate]
  rw [hrate]
  rw [integral_map (by fun_prop : Measurable (fun y : Vec d =>
    x + Real.sqrt (2 * s.toNNReal : NNReal) • y)).aemeasurable hf.aestronglyMeasurable]

/-- The heat average at zero is the original datum. -/
theorem heat_zero (f : Vec d → ℝ) (hf : Measurable f) (x : Vec d) : heat 0 f x = f x := by
  rw [heat_eq_standard 0 f hf]
  simp

end
end SpontaneousStochasticity.Sharp.Heat
