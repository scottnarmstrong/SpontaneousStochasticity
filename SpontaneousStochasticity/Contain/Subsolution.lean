module

public import Algsuperdiff.StochasticProcess.Common.DivergenceForm.ScalarWeakSolution
import Algsuperdiff.Section4.Provider.ExcessDecay.EquationRestrictionZeroExtension

/-! # Weak matrix subsolutions on open sets -/

public section

namespace SpontaneousStochasticity.Contain

open Homogenization MeasureTheory
open DivergenceFormProcess.Form Algsuperdiff.Section4.Provider.ExcessDecay

variable {d : ℕ} {U V : Set (Vec d)}

/-- The weak inequality `-div (a ∇u) ≤ 0` for nonnegative zero-trace tests.
The subsolution itself may have nonzero trace. -/
@[expose] def IsWeakMatrixSubsolution (a : CoeffField d) (U : Set (Vec d))
    (u : H1Function U) : Prop :=
  ∀ φ : H10Function U, (∀ᵐ x ∂volume.restrict U, 0 ≤ φ.toH1Function.toFun x) →
    (∫ x in U, vecDot (matVecMul (a x) (u.grad x)) (φ.toH1Function.grad x)) ≤ 0

/-- A nonnegative discounted homogeneous solution is a weak subsolution. -/
theorem containment_subsolution_of_discounted_eq {a : CoeffField d} {u : H1Function U}
    {lam : ℝ} (hlam : 0 ≤ lam)
    (hu : IsScalarForcedWeakSolution a U (fun x => -(lam * u.toFun x)) u)
    (hu0 : ∀ᵐ x ∂volume.restrict U, 0 ≤ u.toFun x) :
    IsWeakMatrixSubsolution a U u := by
  intro φ hφ
  rw [hu.2 φ]
  apply integral_nonpos_of_ae
  filter_upwards [hu0, hφ] with x hx hxφ
  exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (mul_nonneg hlam hx)) hxφ

/-- Restrict weak subsolutions to open subsets by zero extending the tests. -/
theorem containment_subsolution_restrict {a : CoeffField d} {u : H1Function U}
    (hu : IsWeakMatrixSubsolution a U u) (hV : IsOpen V) (hVU : V ⊆ U) :
    IsWeakMatrixSubsolution a V (u.restrict hV hVU) := by
  intro φ hφ
  let ψ := h10ExtendToSuperset φ hV.measurableSet hVU
  have hψ0 : ∀ᵐ x ∂volume.restrict U, 0 ≤ ψ.toH1Function.toFun x := by
    have hbad : ∀ᵐ x ∂(volume.restrict U).restrict V, 0 ≤ φ.toH1Function.toFun x := by
      rwa [Measure.restrict_restrict_of_subset hVU]
    rw [ae_restrict_iff' hV.measurableSet] at hbad
    filter_upwards [hbad] with x hx
    dsimp only [ψ]
    rw [h10ExtendToSuperset_toFun]
    by_cases hxV : x ∈ V
    · simpa only [h10ZeroExtension_of_mem φ hxV] using hx hxV
    · rw [h10ZeroExtension_of_not_mem φ hxV]
  have hflux : (fun x => vecDot (matVecMul (a x) (u.grad x)) (ψ.toH1Function.grad x)) =
      V.indicator (fun x => vecDot (matVecMul (a x) (u.grad x)) (φ.toH1Function.grad x)) := by
    funext x
    dsimp only [ψ]
    rw [h10ExtendToSuperset_grad]
    by_cases hxV : x ∈ V
    · rw [h10ZeroExtensionGrad_of_mem φ hxV, Set.indicator_of_mem hxV]
    · rw [h10ZeroExtensionGrad_of_not_mem φ hxV, Set.indicator_of_notMem hxV, vecDot_zero_right]
  have hf := hu ψ hψ0
  rw [hflux, integral_indicator hV.measurableSet, Measure.restrict_restrict_of_subset hVU] at hf
  exact hf

end SpontaneousStochasticity.Contain
