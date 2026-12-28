module

public import SpontaneousStochasticity.TranslationSpectral.ProjectionMeasure

/-! # Spatial rescaling of the translation spectrum -/

public section

namespace SpontaneousStochasticity.TranslationSpectral

open MeasureTheory
open scoped ComplexInnerProductSpace ComplexConjugate

variable {E H : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

variable (U : E → H ≃ₗᵢ[ℂ] H)
  (hzero : ∀ v, U 0 v = v) (hadd : ∀ x y v, U (x + y) v = U x (U y v))
  (hcont : ∀ f, Continuous fun x => U x f) (R : ℝ)

/-- The rescaled action, using the displacement `R • x`. -/
@[expose] def rescaledUnitaryAction (x : E) : H ≃ₗᵢ[ℂ] H := U (R • x)

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [CompleteSpace H] in
include hzero in
theorem rescaledUnitaryAction_zero (f : H) :
    rescaledUnitaryAction U R 0 f = f := by
  rw [rescaledUnitaryAction, smul_zero, hzero]

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [CompleteSpace H] in
include hadd in
theorem rescaledUnitaryAction_add (x y : E) (f : H) :
    rescaledUnitaryAction U R (x + y) f =
      rescaledUnitaryAction U R x (rescaledUnitaryAction U R y f) := by
  simp only [rescaledUnitaryAction, smul_add, hadd]

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [CompleteSpace H] in
include hcont in
theorem continuous_rescaledUnitaryAction (f : H) :
    Continuous (fun x => rescaledUnitaryAction U R x f) :=
  (hcont f).comp (continuous_id.const_smul R)

/-- Rescaling pushes the scalar coefficient measure forward by `ξ ↦ R • ξ`. -/
theorem unitaryCoefficientMeasure_rescaled (f : H) :
    (unitaryCoefficientMeasure (rescaledUnitaryAction U R) (rescaledUnitaryAction_zero U hzero R)
      (rescaledUnitaryAction_add U hadd R) f (continuous_rescaledUnitaryAction U hcont R f) :
      Measure E) =
      (unitaryCoefficientMeasure U hzero hadd f (hcont f) : Measure E).map (fun ξ => R • ξ) := by
  have : IsFiniteMeasure
      ((unitaryCoefficientMeasure U hzero hadd f (hcont f) : Measure E).map (fun ξ => R • ξ)) :=
    Measure.isFiniteMeasure_map _ _
  apply Measure.ext_of_charFun
  funext x
  rw [charFun_unitaryCoefficientMeasure, charFun_map_smul, charFun_unitaryCoefficientMeasure]
  rfl

/-- The rescaled resolution assigns to `B` the original projection of its
preimage under multiplication by `R`. -/
theorem unitarySpectralProjection_rescaled (s : Set E) (hs : MeasurableSet s) :
    unitarySpectralProjection (rescaledUnitaryAction U R) (rescaledUnitaryAction_zero U hzero R)
      (rescaledUnitaryAction_add U hadd R) (continuous_rescaledUnitaryAction U hcont R) s hs =
      unitarySpectralProjection U hzero hadd hcont ((fun ξ => R • ξ) ⁻¹' s)
        ((continuous_id.const_smul R).measurable hs) := by
  apply ContinuousLinearMap.coe_inj.mp
  apply (ext_inner_map _ _).mp
  intro f
  have he : ⟪f, unitarySpectralProjection (rescaledUnitaryAction U R)
      (rescaledUnitaryAction_zero U hzero R) (rescaledUnitaryAction_add U hadd R)
      (continuous_rescaledUnitaryAction U hcont R) s hs f⟫ =
      ⟪f, unitarySpectralProjection U hzero hadd hcont ((fun ξ => R • ξ) ⁻¹' s)
        ((continuous_id.const_smul R).measurable hs) f⟫ := by
    rw [inner_unitarySpectralProjection, inner_unitarySpectralProjection,
      unitaryCoefficientMeasure_rescaled U hzero hadd hcont R f, measureReal_def, measureReal_def]
    have hm : Measurable (fun ξ : E => R • ξ) := (continuous_id.const_smul R).measurable
    rw [Measure.map_apply hm hs]
  change ⟪unitarySpectralProjection (rescaledUnitaryAction U R) _ _ _ s hs f, f⟫ =
    ⟪unitarySpectralProjection U hzero hadd hcont ((fun ξ => R • ξ) ⁻¹' s) _ f, f⟫
  simpa only [inner_conj_symm] using congrArg (starRingEnd ℂ) he

end SpontaneousStochasticity.TranslationSpectral
