module

public import SpontaneousStochasticity.Sharp.Interfaces
import SpontaneousStochasticity.Sharp.Interfaces
import SpontaneousStochasticity.Sharp.Heat.Tails
import SpontaneousStochasticity.Sharp.Heat.Bounds
import SpontaneousStochasticity.Sharp.Heat.Geometry
import SpontaneousStochasticity.Classical.CubeGeometry

/-! # Comparison of localized and original averages in the central cube -/

public section

namespace SpontaneousStochasticity.Sharp.Heat

open Homogenization MeasureTheory ProbabilityTheory Set
open scoped NNReal

noncomputable section

variable {d : ℕ}

/-- A difference of bounded continuous heat averages is the average of their difference. -/
theorem heat_sub_eq (f g : Vec d → ℝ) (hf : Continuous f) (hg : Continuous g)
    (B D : ℝ) (hB : ∀ x, |f x| ≤ B) (hD : ∀ x, |g x| ≤ D) (s : ℝ) (x : Vec d) :
    heat s f x - heat s g x = heat s (f-g) x := by
  let μ : Measure (Vec d) := Measure.pi (fun _ : Fin d => gaussianReal 0 (2*s.toNNReal))
  have hI : Integrable (fun y => f (x+y)) μ :=
    Integrable.of_bound (hf.comp (by fun_prop)).aestronglyMeasurable B (ae_of_all _ fun y => hB _)
  have hJ : Integrable (fun y => g (x+y)) μ :=
    Integrable.of_bound (hg.comp (by fun_prop)).aestronglyMeasurable D (ae_of_all _ fun y => hD _)
  exact (integral_sub hI hJ).symm

/-- Two bounded continuously differentiable data have a derivative difference given by the average of the derivative difference. -/
theorem heat_fderiv_sub_eq (f g : Vec d → ℝ) (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g)
    (B D P Q : ℝ) (hB : ∀ x, |f x| ≤ B) (hD : ∀ x, |g x| ≤ D)
    (hP : ∀ x, ‖fderiv ℝ f x‖ ≤ P) (hQ : ∀ x, ‖fderiv ℝ g x‖ ≤ Q)
    (s : ℝ) (x : Vec d) :
    fderiv ℝ (heat s f) x - fderiv ℝ (heat s g) x =
      ∫ y, (fderiv ℝ f (x+y) - fderiv ℝ g (x+y))
        ∂Measure.pi (fun _ : Fin d => gaussianReal 0 (2*s.toNNReal)) := by
  let μ : Measure (Vec d) := Measure.pi (fun _ : Fin d => gaussianReal 0 (2*s.toNNReal))
  have hI : Integrable (fun y => fderiv ℝ f (x+y)) μ :=
    Integrable.of_bound ((hf.continuous_fderiv (by simp)).comp (by fun_prop)).aestronglyMeasurable P
      (ae_of_all _ fun y => hP _)
  have hJ : Integrable (fun y => fderiv ℝ g (x+y)) μ :=
    Integrable.of_bound ((hg.continuous_fderiv (by simp)).comp (by fun_prop)).aestronglyMeasurable Q
      (ae_of_all _ fun y => hQ _)
  rw [heat_fderiv s f hf B P hB hP, heat_fderiv s g hg D Q hD hQ]
  exact (integral_sub hI hJ).symm

end
end SpontaneousStochasticity.Sharp.Heat
