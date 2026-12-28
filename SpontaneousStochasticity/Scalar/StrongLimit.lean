module

public import SpontaneousStochasticity.Scalar.Variance
import SpontaneousStochasticity.LimitSelection.InviscidFamily
import SpontaneousStochasticity.Statements.Defs.IsStrongMarkovPathFamily
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.Mul
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! # Convergence of scalar mass densities in L¹ -/

public section

namespace SpontaneousStochasticity.Scalar

open Algsuperdiff.Frozen.Assumptions Filter Homogenization MarkovProcess
open MarkovProcess.Semigroup MeasureTheory Set TopologicalSpace
open Interfaces.Invariance
open scoped BoundedContinuousFunction ENNReal NNReal Topology

/-- Nonnegative densities of equal mass that converge pointwise converge in
`L¹`. -/
theorem scalar_square_mass_tendsto {ι X : Type*} [MeasurableSpace X] {μ : Measure X}
    {l : Filter ι} [l.IsCountablyGenerated] {q : ι → X → ℝ} {g : X → ℝ}
    (hg : Integrable g μ) (hg₀ : ∀ x, 0 ≤ g x)
    (hq : ∀ i, Integrable (q i) μ) (hq₀ : ∀ i x, 0 ≤ q i x)
    (hmass : ∀ i, (∫ x, q i x ∂μ) = ∫ x, g x ∂μ)
    (hlim : ∀ x, Tendsto (fun i => q i x) l (𝓝 (g x))) :
    Tendsto (fun i => ∫ x, |q i x - g x| ∂μ) l (𝓝 0) := by
  let deficit i := fun x => g x - min (q i x) (g x)
  have hb (i : ι) (x : X) : ‖deficit i x‖ ≤ g x := by
    rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr (min_le_right _ _))]
    exact sub_le_self _ (le_min (hq₀ i x) (hg₀ x))
  have hmeas (i : ι) : AEStronglyMeasurable (deficit i) μ :=
    (hg.aemeasurable.sub ((hq i).aemeasurable.min hg.aemeasurable)).aestronglyMeasurable
  have hint (i : ι) : Integrable (deficit i) μ := hg.mono' (hmeas i) (.of_forall (hb i))
  have hD : Tendsto (fun i => ∫ x, deficit i x ∂μ) l (𝓝 (∫ _ : X, (0 : ℝ) ∂μ)) := by
    apply tendsto_integral_filter_of_dominated_convergence g
    · exact .of_forall hmeas
    · exact .of_forall fun i => .of_forall (hb i)
    · exact hg
    · refine .of_forall fun x => ?_
      simpa only [deficit, min_self, sub_self] using
        (tendsto_const_nhds (x := g x)).sub ((hlim x).min (tendsto_const_nhds (x := g x)))
  have he (i : ι) : (∫ x, |q i x - g x| ∂μ) = 2 * ∫ x, deficit i x ∂μ := by
    have heq (x : X) : |q i x - g x| = (q i x - g x) + 2 * deficit i x := by
      rcases le_total (q i x) (g x) with h | h
      · rw [abs_of_nonpos (sub_nonpos.mpr h), show deficit i x = g x - q i x by
          simp only [deficit, min_eq_left h]]
        ring
      · rw [abs_of_nonneg (sub_nonneg.mpr h), show deficit i x = 0 by
          simp only [deficit, min_eq_right h, sub_self], mul_zero, add_zero]
    simp_rw [heq]
    have hsub : Integrable (fun x => q i x - g x) μ := (hq i).sub hg
    rw [integral_add hsub ((hint i).const_mul 2), integral_sub (hq i) hg,
      hmass i, sub_self, zero_add, integral_const_mul]
  simpa only [he, integral_zero, mul_zero] using hD.const_mul 2

private theorem scalar_weak_eval {d : ℕ} {ι : Type*} {l : Filter ι}
    {L : Vec d → PathLaw d} {L' : ι → Vec d → PathLaw d}
    (hL : ∀ x, Tendsto (fun i => L' i x) l (𝓝 (L x))) (T : ℝ≥0)
    (g : Vec d →ᵇ ℝ) (x : Vec d) :
    Tendsto (fun i => ∫ w, g (w T) ∂(L' i x).toMeasure) l
      (𝓝 (∫ w, g (w T) ∂(L x).toMeasure)) :=
  ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp (hL x)
    (g.compContinuous ⟨_, ContinuousPath.continuous_eval T⟩)

private theorem scalar_measure_of_weakBorel {X : Type*} [MeasurableSpace X] {d : ℕ}
    {L : X → PathLaw d} (h : @Measurable _ _ inferInstance (borel (PathLaw d)) L) :
    Measurable (fun x => (L x).toMeasure) := by
  let : MeasurableSpace (PathLaw d) := borel (PathLaw d)
  let : BorelSpace (PathLaw d) := ⟨rfl⟩
  refine (Measurable.measure_of_isPiSystem_of_isProbabilityMeasure
    (μ := ProbabilityMeasure.toMeasure) BorelSpace.measurable_eq isPiSystem_isOpen ?_).comp h
  intro U hU
  have hl : LowerSemicontinuous (fun p : PathLaw d => p.toMeasure U) :=
    lowerSemicontinuous_iff_le_liminf.mpr fun p =>
      ProbabilityMeasure.le_liminf_measure_open_of_tendsto tendsto_id (show IsOpen U from hU)
  exact hl.measurable

end SpontaneousStochasticity.Scalar
