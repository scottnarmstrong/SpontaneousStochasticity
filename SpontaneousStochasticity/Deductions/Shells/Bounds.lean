module
public import SpontaneousStochasticity.Deductions.Shells.Jets

/-! # Comparing the weighted open-cube observable with the closed-cube jet -/

open MeasureTheory ProbabilityTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions ShellField
open scoped Matrix.Norms.Elementwise
noncomputable section
namespace SpontaneousStochasticity.Deductions.Shells
variable {d : ℕ}

private def closedPoint (x : UnitOpenCubePoint d) : ShellCube d :=
  fun i => ⟨x.val i, by
    have hi := mem_openCubeSet_originCube_iff.mp x.property i
    simp only [zpow_zero, mul_one] at hi
    exact ⟨hi.1.le, hi.2.le⟩⟩

private theorem basis_bound {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (A : Vec d →L[ℝ] E) {R : ℝ} (hr : 0 ≤ R) (h : ∀ i, ‖A (basisVec i)‖ ≤ R) :
    ‖A‖ ≤ d * R := by
  apply A.opNorm_le_bound (by positivity)
  intro v
  have he : (∑ i, v i • basisVec i) = v := by
    funext j
    simp [basisVec, Finset.sum_apply, Pi.smul_apply, Pi.single_apply]
  calc
    ‖A v‖ = ‖A (∑ i, v i • basisVec i)‖ := by rw [he]
    _ ≤ ∑ _ : Fin d, ‖v‖ * R := by
      rw [map_sum]
      apply (norm_sum_le _ _).trans
      apply Finset.sum_le_sum
      intro i _
      rw [map_smul, norm_smul]
      exact mul_le_mul (norm_le_pi_norm v i) (h i) (norm_nonneg _) (norm_nonneg _)
    _ = _ := by simp; ring

private theorem component_bounds (j : ShellField d) (x : UnitOpenCubePoint d) :
    ‖j x.val‖ ≤ ‖shellJet j‖ ∧ ‖j.deriv x.val‖ ≤ d * ‖shellJet j‖ ∧
      ‖j.secondDeriv x.val‖ ≤ d * (d * ‖shellJet j‖) := by
  have he (i k : Fin d) : max ‖j x.val i k‖
      (max ‖fun v => j.deriv x.val (basisVec v) i k‖
        ‖fun v u => j.secondDeriv x.val (basisVec v) (basisVec u) i k‖) ≤ ‖shellJet j‖ :=
    (norm_le_pi_norm (shellJet j (closedPoint x) i) k).trans
      ((norm_le_pi_norm _ i).trans ((shellJet j).norm_coe_le_norm _))
  refine ⟨(Matrix.norm_le_iff (norm_nonneg _)).mpr fun i k => le_of_max_le_left (he i k),
    basis_bound _ (norm_nonneg _) fun v => ?_, basis_bound _ (by positivity) fun v =>
      basis_bound _ (norm_nonneg _) fun u => ?_⟩
  · exact (Matrix.norm_le_iff (norm_nonneg _)).mpr fun i k =>
      (norm_le_pi_norm _ v).trans (le_of_max_le_left (le_of_max_le_right (he i k)))
  · exact (Matrix.norm_le_iff (norm_nonneg _)).mpr fun i k =>
      (norm_le_pi_norm _ u).trans ((norm_le_pi_norm _ v).trans
        (le_of_max_le_right (le_of_max_le_right (he i k))))

private theorem operator_bound (A : Mat d) :
    matrixOperatorNorm A ≤ (d : ℝ) ^ 2 * ‖A‖ := by
  refine (matrixOperatorNorm_le_matrixFrobeniusNorm A).trans
    ((matrixFrobeniusNorm_le_sum_abs_entries A).trans ?_)
  calc
    _ ≤ ∑ _ : Fin d, ∑ _ : Fin d, ‖A‖ :=
      Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun k _ =>
        Matrix.norm_entry_le_entrywise_sup_norm A
    _ = _ := by simp [sq, mul_assoc]

private theorem second_bound (H : MatrixSecondDerivative d) :
    matrixSecondDerivativeNorm H ≤ (d : ℝ) ^ 2 * ‖H‖ := by
  refine (matrixSecondDerivativeNorm_le_iff _ _).mpr ⟨by positivity, fun v hv => ?_⟩
  apply (matrixDerivativeNorm_le_sq_mul_norm _).trans
  exact mul_le_mul_of_nonneg_left ((H.le_opNorm v).trans (mul_le_of_le_one_right
    (norm_nonneg _) ((norm_vec_le_vecNorm v).trans hv))) (sq_nonneg _)

/-- The three induced norms are controlled by the uniform coordinate jet. -/
public theorem observable_bound (d : ℕ) :
    ∃ D : ℝ, 0 < D ∧ ∀ j : ShellField d, j2Observable d j ≤ D * ‖shellJet j‖ := by
  refine ⟨1 + d ^ 2 * (1 + Real.sqrt d * d + d ^ 3 : ℝ), by positivity, fun j => ?_⟩
  let R := ‖shellJet j‖
  have hr : 0 ≤ R := norm_nonneg _
  have h0 : unitCubeValueNorm j ≤ d ^ 2 * R := by
    apply csSup_le (Set.range_nonempty _)
    rintro _ ⟨_ | x, rfl⟩
    · exact mul_nonneg (sq_nonneg _) hr
    exact (operator_bound _).trans (mul_le_mul_of_nonneg_left (component_bounds j x).1
      (sq_nonneg _))
  have h1 : unitCubeDerivNorm j ≤ d ^ 2 * (d * R) := by
    apply csSup_le (Set.range_nonempty _)
    rintro _ ⟨_ | x, rfl⟩
    · exact mul_nonneg (sq_nonneg _) (by positivity)
    exact (matrixDerivativeNorm_le_sq_mul_norm _).trans (mul_le_mul_of_nonneg_left
      (component_bounds j x).2.1 (sq_nonneg _))
  have h2 : unitCubeSecondDerivNorm j ≤ d ^ 2 * (d * (d * R)) := by
    refine (unitCubeSecondDerivNorm_le_iff j _).mpr ⟨by positivity, fun x => ?_⟩
    exact (second_bound _).trans (mul_le_mul_of_nonneg_left (component_bounds j x).2.2
      (sq_nonneg _))
  unfold j2Observable
  refine (add_le_add (add_le_add h0 (mul_le_mul_of_nonneg_left h1 (Real.sqrt_nonneg _)))
    (mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg _))).trans ?_
  unfold R
  linarith [norm_nonneg (shellJet j)]
