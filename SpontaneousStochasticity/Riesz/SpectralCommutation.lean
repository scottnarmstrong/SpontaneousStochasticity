module

public import SpontaneousStochasticity.TranslationSpectral.ProjectionMeasure
import SpontaneousStochasticity.TranslationSpectral.CyclicIntertwining

/-! # Intertwining of translation multipliers

A bounded map that intertwines two actions also intertwines their bounded
Borel calculi. The proof compares both sides on a common scalar spectral
space, where linear combinations of Fourier characters are dense.
-/

public section

namespace SpontaneousStochasticity.Riesz

open MeasureTheory BoundedContinuousFunction TranslationSpectral
open scoped ENNReal

variable {E H K : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

variable {U : E → H ≃ₗᵢ[ℂ] H} {V : E → K ≃ₗᵢ[ℂ] K}
  (hU₀ : ∀ f, U 0 f = f) (hUadd : ∀ x y f, U (x + y) f = U x (U y f))
  (hU : ∀ f, Continuous fun x => U x f)
  (hV₀ : ∀ g, V 0 g = g) (hVadd : ∀ x y g, V (x + y) g = V x (V y g))
  (hV : ∀ g, Continuous fun x => V x g)

omit [FiniteDimensional ℝ E] in
private theorem restrict_character {μ ν : Measure E} [IsFiniteMeasure μ]
    [IsFiniteMeasure ν] (h : μ ≤ (1 : ℝ≥0∞) • ν) (x : E) :
    shellLpRestrict ENNReal.one_ne_top h (shellCharacterLp ν x) = shellCharacterLp μ x := by
  have hle : μ ≤ ν := by simpa only [one_smul] using h
  apply Lp.ext
  exact (ae_shellLpRestrict ENNReal.one_ne_top h _).trans
    (((Measure.absolutelyContinuous_of_le hle).ae_eq (ae_shellCharacterLp ν x)).trans
      (ae_shellCharacterLp μ x).symm)

/-- Intertwining the translations intertwines every bounded Borel multiplier. -/
theorem intertwines_unitaryBoundedMultiplier
    (T : H →L[ℂ] K) (hT : ∀ x f, T (U x f) = V x (T f))
    (m : E → ℂ) (hm : Measurable m) {M : ℝ} (hb : ∀ ξ, ‖m ξ‖ ≤ M) (f : H) :
    T (unitaryBoundedMultiplier U hU₀ hUadd hU m hm hb f) =
      unitaryBoundedMultiplier V hV₀ hVadd hV m hm hb (T f) := by
  let μ : Measure E := unitaryCoefficientMeasure U hU₀ hUadd f (hU f)
  let μ' : Measure E := unitaryCoefficientMeasure V hV₀ hVadd (T f) (hV (T f))
  let ν := μ + μ'
  have hu : μ ≤ (1 : ℝ≥0∞) • ν := by rw [one_smul]; exact Measure.le_add_right le_rfl
  have hv : μ' ≤ (1 : ℝ≥0∞) • ν := by rw [one_smul]; exact Measure.le_add_left le_rfl
  let A := (unitaryCyclicIsometry U hU₀ hUadd f (hU f)).toContinuousLinearMap.comp
    (shellLpRestrict ENNReal.one_ne_top hu)
  let B := (unitaryCyclicIsometry V hV₀ hVadd (T f) (hV (T f))).toContinuousLinearMap.comp
    (shellLpRestrict ENNReal.one_ne_top hv)
  have he : T.comp A = B := by
    apply shellCharacterLp_ext
    intro x
    simp only [A, B, ContinuousLinearMap.comp_apply, restrict_character,
      LinearIsometry.coe_toContinuousLinearMap, unitaryCyclicIsometry_character, hT]
  have hlp (ρ : Measure E) [IsFiniteMeasure ρ] : MemLp m 2 ρ :=
    MemLp.of_bound hm.aestronglyMeasurable M (ae_of_all _ hb)
  have he' := DFunLike.congr_fun he ((hlp ν).toLp m)
  simp only [A, B, ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap,
    shellLpRestrict_toLp _ _ (hlp ν) (hlp μ),
    shellLpRestrict_toLp _ _ (hlp ν) (hlp μ')] at he'
  rw [unitaryBoundedMultiplier_apply _ _ _ _ _ _ _ f (hlp μ),
    unitaryBoundedMultiplier_apply _ _ _ _ _ _ _ (T f) (hlp μ')]
  exact he'

/-- Intertwining the translations intertwines the projection of each Borel set. -/
theorem intertwines_unitarySpectralProjection
    (T : H →L[ℂ] K) (hT : ∀ x f, T (U x f) = V x (T f))
    (s : Set E) (hs : MeasurableSet s) (f : H) :
    T (unitarySpectralProjection U hU₀ hUadd hU s hs f) =
      unitarySpectralProjection V hV₀ hVadd hV s hs (T f) := by
  let m := s.indicator fun _ => (1 : ℂ)
  have hm : Measurable m := measurable_const.indicator hs
  have hb (ξ : E) : ‖m ξ‖ ≤ 1 := by
    by_cases h : ξ ∈ s <;> simp [m, h]
  have hIndicator (μ : Measure E) [IsFiniteMeasure μ] :
      (MemLp.of_bound hm.aestronglyMeasurable 1 (ae_of_all μ hb)).toLp m =
        indicatorConstLp 2 hs (measure_ne_top μ s) (1 : ℂ) := by
    apply Lp.ext
    exact (MemLp.coeFn_toLp _).trans (indicatorConstLp_coeFn).symm
  have hleft : unitaryBoundedMultiplier U hU₀ hUadd hU m hm hb f =
      unitarySpectralProjection U hU₀ hUadd hU s hs f := by
    rw [unitaryBoundedMultiplier_apply _ _ _ _ _ _ _ _
      (MemLp.of_bound hm.aestronglyMeasurable 1 (ae_of_all _ hb)),
      unitarySpectralProjection_apply]
    change unitaryCyclicIsometry U hU₀ hUadd f (hU f) _ = _
    rw [hIndicator]
  have hright : unitaryBoundedMultiplier V hV₀ hVadd hV m hm hb (T f) =
      unitarySpectralProjection V hV₀ hVadd hV s hs (T f) := by
    rw [unitaryBoundedMultiplier_apply _ _ _ _ _ _ _ _
      (MemLp.of_bound hm.aestronglyMeasurable 1 (ae_of_all _ hb)),
      unitarySpectralProjection_apply]
    change unitaryCyclicIsometry V hV₀ hVadd (T f) (hV (T f)) _ = _
    rw [hIndicator]
  rw [← hleft, ← hright]
  exact intertwines_unitaryBoundedMultiplier hU₀ hUadd hU hV₀ hVadd hV T hT m hm hb f

end SpontaneousStochasticity.Riesz
