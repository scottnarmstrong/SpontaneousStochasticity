module

public import SpontaneousStochasticity.Compare.Clipping
public import SpontaneousStochasticity.Grad.BoundedSolve
public import SpontaneousStochasticity.Grad.SkewFieldFlux
import Mathlib.Analysis.Normed.Operator.Basic
import Mathlib.Analysis.Normed.Operator.NormedSpace
import Mathlib.Analysis.Normed.Ring.Units

/-! # The common carrier for the signed comparison equations -/

public section

namespace SpontaneousStochasticity.Compare

open Grad Homogenization Homogenization.Book.Ch02 MeasureTheory
open scoped ENNReal InnerProductSpace

variable {d : ℕ} {gamma cstar : ℝ} {P : ProbabilityMeasure (ShellSequence d)}

/-- The stationary Riesz projection in its orthogonal projection representation. -/
noncomputable abbrev comparisonProjection (P : ProbabilityMeasure (ShellSequence d)) :
    ShellGradientL2 P →L[ℝ] ShellGradientL2 P :=
  (shellPotentialSpace P ⟨MeasurableSpace.pi, le_rfl⟩).toSubmodule.starProjection

/-- The variational equation of the comparison problem. Use sign scalars 1 and −1 for the
coefficient (I ± B_tr). All solutions live in the same full potential space. -/
@[expose] def IsComparisonSolution
    (K : Lp (HilbertVec d →L[ℝ] HilbertVec d) ∞ P.toMeasure)
    (sign : ℝ) (H V : ShellGradientL2 P) : Prop :=
  V ∈ shellPotentialSpace P ⟨MeasurableSpace.pi, le_rfl⟩ ∧
    V + sign • shellBoundedCoefficientOperator K V + H ∈
      (shellPotentialSpace P ⟨MeasurableSpace.pi, le_rfl⟩).toSubmoduleᗮ

/-- On the potential space the weak equation is the projected inverse equation. -/
theorem isComparisonSolution_iff_projected
    (K : Lp (HilbertVec d →L[ℝ] HilbertVec d) ∞ P.toMeasure)
    (sign : ℝ) (H V : ShellGradientL2 P) :
    IsComparisonSolution K sign H V ↔
      V + sign • comparisonProjection P (shellBoundedCoefficientOperator K V) =
        -comparisonProjection P H := by
  let S := (shellPotentialSpace P ⟨MeasurableSpace.pi, le_rfl⟩).toSubmodule
  let R := comparisonProjection P
  have hr {u : ShellGradientL2 P} : R u = 0 ↔ u ∈ Sᗮ := by
    change u ∈ R.toLinearMap.ker ↔ _
    rw [Submodule.ker_starProjection]
  have hsum : R (V + sign • shellBoundedCoefficientOperator K V + H) =
      R V + sign • R (shellBoundedCoefficientOperator K V) + R H := by
    rw [map_add, map_add, map_smul]
  change V ∈ S ∧ V + sign • shellBoundedCoefficientOperator K V + H ∈ Sᗮ ↔ _
  constructor
  · rintro ⟨hV, horth⟩
    have hz := hr.mpr horth
    rw [hsum, S.starProjection_eq_self_iff.mpr hV] at hz
    exact eq_neg_of_add_eq_zero_left hz
  · intro hV
    have hmem : V ∈ S := by
      have hv : V = -R H - sign • R (shellBoundedCoefficientOperator K V) :=
        eq_sub_of_add_eq hV
      rw [hv]
      exact S.sub_mem (S.neg_mem (S.starProjection_apply_mem H))
        (S.smul_mem sign (S.starProjection_apply_mem _))
    refine ⟨hmem, hr.mp ?_⟩
    rw [hsum, S.starProjection_eq_self_iff.mpr hmem, hV, neg_add_cancel]

end SpontaneousStochasticity.Compare
