module

public import SpontaneousStochasticity.CurrentResults.Interfaces.Operators
import SpontaneousStochasticity.CurrentResults.Residuals.Coordinates
import SpontaneousStochasticity.CurrentResults.Residuals.Adjoint
import Mathlib.Analysis.InnerProductSpace.Symmetric

/-! # Loads and residuals for the viscous Dirichlet problem -/

public section

namespace SpontaneousStochasticity.CurrentResults

open Homogenization TopologicalSpace Resolvent Yaglom

namespace Residuals

open ContinuousLinearMap

variable {H V : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
variable (lam : PosReal) (R : H →L[ℝ] H) (T : V →L[ℝ] H)

private theorem dissipation_form (h : H) :
    inner ℝ h (dissipationOperator lam R h) =
      inner ℝ h (R.adjoint h) - lam.1 * ‖R.adjoint h‖ ^ 2 := by
  rw [dissipationOperator, sub_apply, smul_apply, smul_apply, add_apply, comp_apply,
    inner_sub_right, real_inner_smul_right, real_inner_smul_right, inner_add_right,
    ← R.adjoint_inner_left h h, ← R.adjoint_inner_left (R.adjoint h) h,
    real_inner_self_eq_norm_sq, real_inner_comm h (R.adjoint h)]
  ring

/-- Polarization identifies the product with the dissipative part, with the
adjoint resolvent acting first in the product of the two resolvents. -/
private theorem product_eq
    (energy : ∀ h, ‖T.adjoint h‖ ^ 2 =
      inner ℝ h (R.adjoint h) - lam.1 * ‖R.adjoint h‖ ^ 2) :
    T.comp T.adjoint = dissipationOperator lam R := by
  let A := T.comp T.adjoint - dissipationOperator lam R
  have ha : IsSelfAdjoint A := by
    rw [isSelfAdjoint_iff']
    simp only [A, dissipationOperator, map_sub, adjoint_comp, adjoint_adjoint, map_smulₛₗ,
      map_add, starRingEnd_apply, star_trivial, add_comm R R.adjoint]
  have hz : A.toLinearMap = 0 := by
    apply ha.isSymmetric.inner_map_self_eq_zero.mp
    intro h
    change inner ℝ (T (T.adjoint h) - dissipationOperator lam R h) h = 0
    rw [real_inner_comm, inner_sub_right, ← T.adjoint_inner_left,
      real_inner_self_eq_norm_sq, energy, dissipation_form, sub_self]
  apply sub_eq_zero.mp
  exact ContinuousLinearMap.ext fun h => LinearMap.congr_fun hz h

omit [CompleteSpace H] in
private theorem square_bound (h y : H) :
    inner ℝ h y - lam.1 * ‖y‖ ^ 2 ≤ (4 * lam.1)⁻¹ * ‖h‖ ^ 2 := by
  have hp : 0 < 4 * lam.1 := mul_pos (by norm_num) lam.2
  have hs := sq_nonneg ‖h - (2 * lam.1) • y‖
  rw [norm_sub_sq_real, real_inner_smul_right, norm_smul, mul_pow, Real.norm_eq_abs,
    sq_abs] at hs
  apply le_of_mul_le_mul_left _ hp
  rw [mul_inv_cancel_left₀ hp.ne']
  linarith only [hs]

/-- Positivity follows from the factorization and the sharp upper bound
from completing the square at the adjoint solution. -/
private theorem dissipation_bounds (he : T.comp T.adjoint = dissipationOperator lam R)
    (h : H) : 0 ≤ inner ℝ h (dissipationOperator lam R h) ∧
      inner ℝ h (dissipationOperator lam R h) ≤ (4 * lam.1)⁻¹ * ‖h‖ ^ 2 := by
  constructor
  · rw [← he, comp_apply, ← T.adjoint_inner_left, real_inner_self_eq_norm_sq]
    exact sq_nonneg _
  · rw [dissipation_form]
    exact square_bound lam h _

end Residuals

open Residuals

/-- Lemma 10.4. The load and residual can be prescribed freely. They determine
the potential and give the exact cost. The divergence-load operator has the
stated gradient adjoint and its product with that adjoint is bounded by 1/(4λ). -/
theorem loadsResiduals : loadsResidualsStmt := by
  intro d _ _ γ hg k M lam ν Q U H V r R D
  let hQ : IsOpenBoundedConvexDomain (Q : Set (Vec d)) := killed_openCube_domain 0 r
  let T := residualOperator hg k hQ lam ν
  have he : T.comp T.adjoint = D := product_eq lam R T (adjoint_norm_sq hg k lam ν M)
  refine ⟨T, residualOperator_weak hg k hQ lam ν, existsUnique_residual hg k hQ ν,
    ?_, ?_, adjoint_eq hg k lam ν M, he, dissipation_bounds lam R T he⟩
  · exact fun t b hb => ⟨potential_eq hg k lam ν M t b hb, trialCost_eq hg k hQ lam ν t b hb⟩
  · intro p b
    obtain ⟨t, hp, hb⟩ := exists_trial hg k hQ lam ν p b
    refine ⟨t, hp, hb, ?_⟩
    rw [← hp]
    exact potential_eq hg k lam ν M t b hb

end SpontaneousStochasticity.CurrentResults
