module

public import SpontaneousStochasticity.Statements.Defs.IsStrongMarkovPathFamily
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable

/-! # Bounds for path integrals outside compact sets -/

public section

namespace SpontaneousStochasticity.Markov

open Filter Homogenization MarkovProcess MeasureTheory Set
open scoped BoundedContinuousFunction ENNReal NNReal Topology

/-- A probability-law expectation is bounded by the supremum norm of the test. -/
theorem norm_pathLaw_integral_le {d : ℕ} (μ : PathLaw d) (F : ContinuousPath (Vec d) →ᵇ ℝ) :
    ‖∫ w, F w ∂μ.toMeasure‖ ≤ ‖F‖ := by
  simpa using norm_integral_le_of_norm_le_const
    (μ := μ.toMeasure) (ae_of_all _ F.norm_coe_le_norm)

private theorem markov_integral_split_bound {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] {S : Set X} (hS : MeasurableSet S)
    {G : X → ℝ} (hG : Integrable G μ) {a b : ℝ} (ha : 0 ≤ a)
    (hsmall : ∀ x ∈ S, ‖G x‖ ≤ a) (hlarge : ∀ x ∉ S, ‖G x‖ ≤ b) :
    ‖∫ x, G x ∂μ‖ ≤ a + b * (μ Sᶜ).toReal := by
  have hpart : ∀ (T : Set X), MeasurableSet T → ∀ C : ℝ,
      (∀ x ∈ T, ‖G x‖ ≤ C) → ‖∫ x in T, G x ∂μ‖ ≤ C * (μ T).toReal := by
    intro T hT C hC
    have h := norm_integral_le_of_norm_le_const (μ := μ.restrict T)
      ((ae_restrict_mem hT).mono hC)
    rwa [measureReal_def, Measure.restrict_apply MeasurableSet.univ, univ_inter] at h
  rw [← integral_add_compl hS hG]
  refine (norm_add_le _ _).trans (add_le_add ?_ (hpart Sᶜ hS.compl b hlarge))
  calc
    ‖∫ x in S, G x ∂μ‖ ≤ a * (μ S).toReal := hpart S hS a hsmall
    _ ≤ a * 1 := mul_le_mul_of_nonneg_left (by
      simpa only [ENNReal.toReal_one] using ENNReal.toReal_mono (by simp) (prob_le_one (μ := μ))) ha
    _ = a := mul_one _

/-- The bound for the replacement of the transition, with a pointwise upper bound for the supremum
on the compact set. The same estimate applies to a bounded continuous test of the entire future
path. -/
theorem limitMarkov_compactError_bound {d : ℕ}
    (V L : Vec d → PathLaw d)
    (hV : @Measurable _ _ inferInstance (borel (PathLaw d)) V) (hL : Continuous L)
    (x : Vec d) (t : ℝ≥0) (Xi F : ContinuousPath (Vec d) →ᵇ ℝ)
    (K : Set (Vec d)) (hK : IsCompact K) (B : ℝ) (hB : 0 ≤ B)
    (hlocal : ∀ y ∈ K,
      ‖(∫ u, F u ∂(V y).toMeasure) - ∫ u, F u ∂(L y).toMeasure‖ ≤ B) :
    ‖∫ w, Xi w * ((∫ u, F u ∂(V (w t)).toMeasure) -
      ∫ u, F u ∂(L (w t)).toMeasure) ∂(V x).toMeasure‖ ≤
      ‖Xi‖ * (B + 2 * ‖F‖ * ((V x).toMeasure {w | w t ∉ K}).toReal) := by
  let G (w : ContinuousPath (Vec d)) :=
    Xi w * ((∫ u, F u ∂(V (w t)).toMeasure) - ∫ u, F u ∂(L (w t)).toMeasure)
  let S := (ContinuousPath.eval t) ⁻¹' K
  have hS : MeasurableSet S :=
    hK.isClosed.measurableSet.preimage (ContinuousPath.continuous_eval t).measurable
  let : MeasurableSpace (PathLaw d) := borel (PathLaw d)
  let : BorelSpace (PathLaw d) := ⟨rfl⟩
  have hGmeas : Measurable G := by
    have hE := (ProbabilityMeasure.continuous_integral_boundedContinuousFunction F).measurable
    exact Xi.continuous.measurable.mul (((hE.comp hV).comp
      (ContinuousPath.continuous_eval t).measurable).sub
      ((hE.comp hL.measurable).comp (ContinuousPath.continuous_eval t).measurable))
  have hglobal (w : ContinuousPath (Vec d)) : ‖G w‖ ≤ ‖Xi‖ * (2 * ‖F‖) := by
    rw [show G w = _ from rfl, norm_mul]
    refine mul_le_mul (Xi.norm_coe_le_norm _) ?_ (norm_nonneg _) (norm_nonneg _)
    refine (norm_sub_le _ _).trans ?_
    rw [two_mul]
    exact add_le_add (norm_pathLaw_integral_le _ _) (norm_pathLaw_integral_le _ _)
  have hG : Integrable G (V x).toMeasure :=
    Integrable.of_bound hGmeas.aestronglyMeasurable _ (ae_of_all _ hglobal)
  have h := markov_integral_split_bound (V x).toMeasure hS hG
    (mul_nonneg (norm_nonneg Xi) hB) (fun w hw => by
      rw [show G w = _ from rfl, norm_mul]
      exact mul_le_mul (Xi.norm_coe_le_norm _) (hlocal (w t) hw)
        (norm_nonneg _) (norm_nonneg _)) (fun w _ => hglobal w)
  change _ ≤ ‖Xi‖ * B + ‖Xi‖ * (2 * ‖F‖) *
    ((V x).toMeasure {w | w t ∉ K}).toReal at h
  simpa only [mul_add, mul_assoc] using h

end SpontaneousStochasticity.Markov
