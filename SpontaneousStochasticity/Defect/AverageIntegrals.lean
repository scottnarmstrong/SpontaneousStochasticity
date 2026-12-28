module

public import Homogenization.Besov.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality

/-! # Finite descendant averages on the shell probability space -/

public section

namespace SpontaneousStochasticity.Defect

open Homogenization MeasureTheory

/-- Descendant averaging is a finite linear combination and commutes
with integration on an arbitrary sample space. -/
theorem finiteCutoff_integral_descendantsAverage {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {d : ℕ} (Q : TriadicCube d) (j : ℕ) (X : TriadicCube d → Ω → ℝ)
    (hX : ∀ R ∈ descendantsAtDepth Q j, Integrable (X R) μ) :
    Integrable (fun ω => descendantsAverage Q j (fun R => X R ω)) μ ∧
      (∫ ω, descendantsAverage Q j (fun R => X R ω) ∂μ) =
        descendantsAverage Q j (fun R => ∫ ω, X R ω ∂μ) := by
  dsimp only [descendantsAverage]
  exact ⟨(integrable_finsetSum _ hX).const_mul _, by
    rw [integral_const_mul, integral_finsetSum _ hX]⟩

end SpontaneousStochasticity.Defect
