module

public import SpontaneousStochasticity.TranslationSpectral.BoundedCalculus
import SpontaneousStochasticity.Riesz.SpectralCommutation

/-! # Composition of a bounded symbol with a spectral-domain vector -/

public section

namespace SpontaneousStochasticity.Riesz

open MeasureTheory BoundedContinuousFunction TranslationSpectral
open scoped ENNReal

variable {E H : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- A bounded multiplier acts in the cyclic coordinates of the original
vector even when the first applied symbol is unbounded. -/
theorem unitaryBoundedMultiplier_spectralApply
    (U : E → H ≃ₗᵢ[ℂ] H)
    (hzero : ∀ f, U 0 f = f) (hadd : ∀ x y f, U (x + y) f = U x (U y f))
    (hcont : ∀ f, Continuous fun x => U x f)
    (f : H) (a b : E → ℂ) (ha : Measurable a) {A : ℝ} (hA : ∀ ξ, ‖a ξ‖ ≤ A)
    (hb : MemLp b 2 (unitaryCoefficientMeasure U hzero hadd f (hcont f) : Measure E))
    (hab : MemLp (fun ξ => a ξ * b ξ) 2
      (unitaryCoefficientMeasure U hzero hadd f (hcont f) : Measure E)) :
    unitaryBoundedMultiplier U hzero hadd hcont a ha hA
        (unitarySpectralApply U hzero hadd hcont f b hb) =
      unitarySpectralApply U hzero hadd hcont f _ hab := by
  let μ : Measure E := unitaryCoefficientMeasure U hzero hadd f (hcont f)
  let J := (unitaryCyclicIsometry U hzero hadd f (hcont f)).toContinuousLinearMap
  let M := unitaryBoundedMultiplier U hzero hadd hcont a ha hA
  have ha₂ : MemLp a 2 μ := MemLp.of_bound ha.aestronglyMeasurable A (ae_of_all _ hA)
  have haTop : MemLp a ∞ μ := memLp_top_of_bound ha.aestronglyMeasurable A (ae_of_all _ hA)
  let L := shellLpMultiply μ (haTop.toLp a)
  have he : M.comp J = J.comp L := by
    apply shellCharacterLp_ext
    intro x
    change M (J (shellCharacterLp μ x)) = J (L (shellCharacterLp μ x))
    have hj : J (shellCharacterLp μ x) = U x f :=
      unitaryCyclicIsometry_character U hzero hadd f (hcont f) x
    have hc : ∀ y v, U x (U y v) = U y (U x v) := fun y v => by
      rw [← hadd, ← hadd, add_comm x y]
    have hM : U x (M f) = M (U x f) :=
      intertwines_unitaryBoundedMultiplier hzero hadd hcont hzero hadd hcont
        (U x).toContinuousLinearEquiv.toContinuousLinearMap hc a ha hA f
    rw [hj, ← hM]
    dsimp only [M]
    rw [unitaryBoundedMultiplier_apply U hzero hadd hcont a ha hA f ha₂]
    change U x (unitaryCyclicIsometry U hzero hadd f (hcont f) (ha₂.toLp a)) = _
    rw [unitaryCyclicIsometry_intertwines U hzero hadd f (hcont f)]
    apply congrArg J
    apply Lp.ext
    filter_upwards [ae_shellLpMultiply μ (BoundedContinuousFunction.toLp ∞ μ ℂ (innerProbChar x))
      (ha₂.toLp a), BoundedContinuousFunction.coeFn_toLp ∞ μ ℂ (innerProbChar x),
      ha₂.coeFn_toLp, ae_shellLpMultiply μ (haTop.toLp a) (shellCharacterLp μ x),
      haTop.coeFn_toLp, ae_shellCharacterLp μ x] with ξ h₁ h₂ h₃ h₄ h₅ h₆
    change _ = L (shellCharacterLp μ x) ξ
    exact h₁.trans (by rw [h₂, h₃, show L (shellCharacterLp μ x) ξ = _ from h₄, h₅, h₆, mul_comm])
  have hL : L (hb.toLp b) = hab.toLp _ := by
    apply Lp.ext
    filter_upwards [ae_shellLpMultiply μ (haTop.toLp a) (hb.toLp b),
      haTop.coeFn_toLp, hb.coeFn_toLp, hab.coeFn_toLp] with ξ h₁ h₂ h₃ h₄
    change L (hb.toLp b) ξ = _
    exact h₁.trans (by rw [h₂, h₃, h₄])
  change (M.comp J) (hb.toLp b) = J (hab.toLp _)
  rw [he, ContinuousLinearMap.comp_apply, hL]

end SpontaneousStochasticity.Riesz
