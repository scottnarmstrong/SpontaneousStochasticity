module

public import Algsuperdiff.Assumptions.ShellField.Basic
import Mathlib.Analysis.Calculus.ContDiff.Basic

/-! # Constructing shell fields from skew-symmetric (C^2) functions -/

public section

namespace SpontaneousStochasticity.Gaussian

open Algsuperdiff.Frozen.Assumptions Homogenization
open scoped Matrix.Norms.Elementwise

variable {d : ℕ} {f : Vec d → Mat d}

/-- Bundle the values and the first two Fréchet derivatives of a skew-symmetric field. -/
noncomputable def shellFieldOfContDiff (f : Vec d → Mat d) (hf : ContDiff ℝ 2 f)
    (hskew : ∀ x i k, f x i k = -f x k i) : ShellField d := by
  have h₁ : ContDiff ℝ 1 (fderiv ℝ f) :=
    hf.fderiv_right (m := 1) (by norm_num)
  have hc : Continuous (fderiv ℝ (fderiv ℝ f)) :=
    h₁.continuous_fderiv (by norm_num)
  exact ⟨⟨⟨f, hf.continuous⟩, ⟨fderiv ℝ f, h₁.continuous⟩,
    ⟨fderiv ℝ (fderiv ℝ f), hc⟩⟩,
    fun x => (hf.differentiable (by norm_num) x).hasFDerivAt,
    fun x => (h₁.differentiable (by norm_num) x).hasFDerivAt,
    hskew⟩

@[simp]
theorem shellFieldOfContDiff_apply (hf : ContDiff ℝ 2 f)
    (hskew : ∀ x i k, f x i k = -f x k i) (x : Vec d) :
    shellFieldOfContDiff f hf hskew x = f x := by
  unfold shellFieldOfContDiff
  rfl

@[simp]
theorem shellFieldOfContDiff_deriv (hf : ContDiff ℝ 2 f)
    (hskew : ∀ x i k, f x i k = -f x k i) (x : Vec d) :
    (shellFieldOfContDiff f hf hskew).deriv x = fderiv ℝ f x := by
  unfold shellFieldOfContDiff ShellField.deriv
  rfl

@[simp]
theorem shellFieldOfContDiff_secondDeriv (hf : ContDiff ℝ 2 f)
    (hskew : ∀ x i k, f x i k = -f x k i) (x : Vec d) :
    (shellFieldOfContDiff f hf hskew).secondDeriv x = fderiv ℝ (fderiv ℝ f) x := by
  unfold shellFieldOfContDiff ShellField.secondDeriv
  rfl

end SpontaneousStochasticity.Gaussian
