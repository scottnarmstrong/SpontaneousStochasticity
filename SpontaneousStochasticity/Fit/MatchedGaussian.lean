module

public import SpontaneousStochasticity.Statements.Defs.GaussianLaw
public import Homogenization.Book.Ch02.Theorems.MatrixOperatorNorm
public import SpontaneousStochasticity.Statements.Defs.GaussianFitDistance
import SpontaneousStochasticity.Statements.Defs.GaussianLaw
import Mathlib.Probability.Distributions.Gaussian.Fernique
import SpontaneousStochasticity.Statements.Defs.GaussianFitDistance
import Homogenization.Book.Ch02.Theorems.MatrixOperatorNorm
import Mathlib.Tactic.NoncommRing
import SpontaneousStochasticity.Fit.Measurability
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-! # The bound for the moment-matched Gaussian -/

public section

namespace SpontaneousStochasticity.Fit

open Homogenization Homogenization.Book.Ch02 Matrix MeasureTheory Set
open scoped BoundedContinuousFunction MatrixOrder

private theorem fit_BL_tests_bounded {d : ℕ} (μ ν : ProbabilityMeasure (Vec d)) :
    ∀ v ∈ {v : ℝ | ∃ (g : Vec d →ᵇ ℝ) (K : ℝ), 0 ≤ K ∧ ‖g‖ + K ≤ 1 ∧
      (∀ x y, |g x - g y| ≤ K * euclideanDist x y) ∧
      v = |(∫ x, g x ∂μ.toMeasure) - ∫ x, g x ∂ν.toMeasure|}, v ≤ 2 := by
  rintro _ ⟨g, K, hK, hg, _, rfl⟩
  have hn := (le_add_of_nonneg_right hK).trans hg
  have hμ : |∫ x, g x ∂μ.toMeasure| ≤ 1 :=
    (BoundedContinuousFunction.norm_integral_le_norm (μ := μ.toMeasure) g).trans hn
  have hν : |∫ x, g x ∂ν.toMeasure| ≤ 1 :=
    (BoundedContinuousFunction.norm_integral_le_norm (μ := ν.toMeasure) g).trans hn
  exact (abs_sub _ _).trans (by linarith only [hμ, hν])

/-- The normalized bounded-Lipschitz distance is at most two on probability laws. -/
theorem fit_boundedLipschitzDist_le_two {d : ℕ} (μ ν : ProbabilityMeasure (Vec d)) :
    boundedLipschitzDist μ ν ≤ 2 := by
  unfold boundedLipschitzDist
  exact csSup_le ⟨0, 0, 0, le_rfl, by simp, by simp, by simp⟩ (fit_BL_tests_bounded μ ν)

private theorem fit_BL_triangle {d : ℕ} (μ ν η : ProbabilityMeasure (Vec d)) :
    boundedLipschitzDist μ η ≤ boundedLipschitzDist μ ν + boundedLipschitzDist ν η := by
  unfold boundedLipschitzDist
  refine csSup_le ⟨0, 0, 0, le_rfl, by simp, by simp, by simp⟩ ?_
  rintro _ ⟨g, K, hK, hg, hLip, rfl⟩
  exact (abs_sub_le (∫ x, g x ∂μ.toMeasure) (∫ x, g x ∂ν.toMeasure)
    (∫ x, g x ∂η.toMeasure)).trans
      (add_le_add (fit_boundedLipschitz_test_le μ ν g K hK hg hLip)
        (fit_boundedLipschitz_test_le ν η g K hK hg hLip))

private theorem fit_euclideanNorm_le_of_abs_coordinate_le {d : ℕ} (z : Vec d)
    {r : ℝ} (hr : 0 ≤ r) (hz : ∀ i, |z i| ≤ r) :
    euclideanNorm z ≤ Real.sqrt d * r := by
  apply (sq_le_sq₀ (euclideanNorm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) hr)).1
  rw [euclideanNorm_sq, vecNormSq, vecDot, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
  calc
    _ ≤ ∑ _ : Fin d, r ^ (2 : ℕ) := by
      refine Finset.sum_le_sum fun i _ => ?_
      rw [← pow_two, ← sq_abs (z i)]
      exact pow_le_pow_left₀ (abs_nonneg _) (hz i) _
    _ = _ := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

private theorem fit_abs_entry_le_frobenius {d : ℕ} (A : Mat d) (i j : Fin d) :
    |A i j| ≤ matrixFrobeniusNorm A := by
  apply (sq_le_sq₀ (abs_nonneg _) (matrixFrobeniusNorm_nonneg _)).1
  rw [sq_abs, matrixFrobeniusNorm, Real.sq_sqrt (matrixFrobeniusNormSq_nonneg _),
    matrixFrobeniusNormSq]
  exact (Finset.single_le_sum (f := fun j => A i j ^ (2 : ℕ)) (fun _ _ => sq_nonneg _) (Finset.mem_univ j)).trans
    (Finset.single_le_sum (f := fun i => ∑ j : Fin d, A i j ^ (2 : ℕ))
      (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ i))

private theorem fit_frobenius_le_of_abs_entry_le {d : ℕ} (A : Mat d) {r : ℝ}
    (h : ∀ i j, |A i j| ≤ r) :
    matrixFrobeniusNorm A ≤ (d : ℝ) ^ (2 : ℕ) * r := by
  refine (matrixFrobeniusNorm_le_sum_abs_entries A).trans ?_
  have hsum : (∑ i : Fin d, ∑ j : Fin d, |A i j|) ≤ ∑ _ : Fin d, ∑ _ : Fin d, r :=
    Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => h i j
  simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc, ← pow_two]
    using hsum

/-- A covariance within one half of (2I) in Frobenius norm is at least the identity. -/
theorem fit_reference_covariance_ge_one {d : ℕ} (S : Mat d) (hS : S.PosSemidef)
    (hSmall : matrixFrobeniusNorm (S - (2 : ℝ) • (1 : Mat d)) ≤ 1 / 2) :
    (S - 1).PosSemidef := by
  let A := S - (2 : ℝ) • (1 : Mat d)
  let L := toEuclideanCLM (𝕜 := ℝ) A
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (hS.isHermitian.sub Matrix.isHermitian_one) ?_
  intro x
  let X := HilbertVec.ofVec x
  have hL : ‖L‖ ≤ 1 / 2 := (matrixOperatorNorm_le_matrixFrobeniusNorm A).trans hSmall
  have hx := (L.le_opNorm X).trans (mul_le_mul_of_nonneg_right hL (norm_nonneg X))
  have hInner := (abs_real_inner_le_norm X (L X)).trans
    (mul_le_mul_of_nonneg_left hx (norm_nonneg X))
  rw [inner_toEuclideanCLM] at hInner
  have hquad : x ⬝ᵥ (A *ᵥ x) + (1 / 2 : ℝ) * (x ⬝ᵥ x) ≥ 0 := by
    have hnorm : ‖X‖ ^ (2 : ℕ) = x ⬝ᵥ x := by
      rw [← euclideanNorm_eq_norm_ofVec, euclideanNorm_sq]
      rfl
    have h := neg_le_abs (x ⬝ᵥ (A *ᵥ x))
    change |x ⬝ᵥ (A *ᵥ x)| ≤ ‖X‖ * (1 / 2 * ‖X‖) at hInner
    rw [show ‖X‖ * (1 / 2 * ‖X‖) = (1 / 2 : ℝ) * ‖X‖ ^ (2 : ℕ) by ring, hnorm] at hInner
    linarith only [h, hInner]
  have hA : S - 1 = A + 1 := by dsimp [A]; module
  rw [hA, add_mulVec, one_mulVec, dotProduct_add, star_trivial]
  have hh : 0 ≤ x ⬝ᵥ x := Finset.sum_nonneg fun _ _ => mul_self_nonneg _
  linarith only [hquad, hh]

end SpontaneousStochasticity.Fit
