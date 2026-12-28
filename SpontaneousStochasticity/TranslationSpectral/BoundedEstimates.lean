module

public import SpontaneousStochasticity.TranslationSpectral.BoundedCalculus

/-! # The norm and positive contraction bounds for Borel symbols -/

public section

namespace SpontaneousStochasticity.TranslationSpectral

open MeasureTheory Set
open scoped ComplexInnerProductSpace

variable {E H : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

variable (U : E → H ≃ₗᵢ[ℂ] H)
  (hzero : ∀ v, U 0 v = v) (hadd : ∀ x y v, U (x + y) v = U x (U y v))
  (hcont : ∀ f, Continuous fun x => U x f)

/-- Clause (i): the multiplier norm is bounded by the supremum of its symbol's modulus. -/
theorem norm_unitaryBoundedMultiplier_le_iSup (m : E → ℂ) (hm : Measurable m)
    (hb : BddAbove (range fun ξ => ‖m ξ‖)) :
    ‖unitaryBoundedMultiplier U hzero hadd hcont m hm
      (M := ⨆ ξ, ‖m ξ‖) (fun ξ => le_ciSup hb ξ)‖ ≤ ⨆ ξ, ‖m ξ‖ :=
  norm_unitaryBoundedMultiplier_le U hzero hadd hcont m hm _

/-- Clause (ii): a real-valued Borel symbol between zero and one satisfies the
positive contraction inequality on all vectors. -/
theorem norm_sq_unitaryBoundedMultiplier_le_inner (m : E → ℝ) (hm : Measurable m)
    (h₀ : ∀ ξ, 0 ≤ m ξ) (h₁ : ∀ ξ, m ξ ≤ 1) (f : H) :
    let T := unitaryBoundedMultiplier U hzero hadd hcont (fun ξ => (m ξ : ℂ))
      (Complex.continuous_ofReal.measurable.comp hm) (M := 1)
      (fun ξ => by rw [Complex.norm_real, Real.norm_of_nonneg (h₀ ξ)]; exact h₁ ξ)
    ‖T f‖ ^ 2 ≤ (⟪f, T f⟫ : ℂ).re := by
  intro T
  have hm' : MemLp (fun ξ => (m ξ : ℂ)) 2
      (unitaryCoefficientMeasure U hzero hadd f (hcont f) : Measure E) :=
    MemLp.of_bound (Complex.continuous_ofReal.measurable.comp hm).aestronglyMeasurable 1
      (ae_of_all _ fun ξ => by rw [Complex.norm_real, Real.norm_of_nonneg (h₀ ξ)]; exact h₁ ξ)
  dsimp only [T]
  rw [unitaryBoundedMultiplier_apply U hzero hadd hcont _ _ _ f hm']
  exact norm_sq_unitarySpectralApply_le_inner U hzero hadd hcont f hm' h₀ h₁

end SpontaneousStochasticity.TranslationSpectral
