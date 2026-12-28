module

public import Algsuperdiff.StochasticProcess.Common.DivergenceForm.Decay.WeightedEnergy
public import Homogenization.Book.Ch02.Theorems.MatrixOperatorNorm
import Mathlib.Tactic.Linarith

/-! # Cutoff energy of the discounted homogeneous equation -/

public section

namespace SpontaneousStochasticity.Contain

open Homogenization Homogenization.Book.Ch02 MeasureTheory
open DivergenceFormProcess.Form DivergenceFormProcess.Decay
open scoped ENNReal

variable {d : ℕ} {U : Set (Vec d)}

private theorem containment_cutoff_absorption {nu A e w : ℝ} (hnu : 0 < nu)
    {a : Mat d} (ha : matrixOperatorNorm a ≤ A) (p q : Vec d) :
    -(2 * e * w * vecDot (matVecMul a p) q) ≤
      nu * (e ^ 2 * vecNormSq p) + (A ^ 2 / nu) * (w ^ 2 * vecNormSq q) := by
  have hp := vecNorm_nonneg p
  have hq := vecNorm_nonneg q
  have hb : |vecDot (matVecMul a p) q| ≤ A * vecNorm p * vecNorm q :=
    (abs_vecDot_le_vecNorm_mul_vecNorm _ _).trans
      (mul_le_mul_of_nonneg_right
        ((vecNorm_matVecMul_le_matrixOperatorNorm_mul_vecNorm _ _).trans
          (mul_le_mul_of_nonneg_right ha hp)) hq)
  calc
    _ ≤ |2 * e * w * vecDot (matVecMul a p) q| := neg_le_abs _
    _ ≤ 2 * |e| * |w| * (A * vecNorm p * vecNorm q) := by
      simp only [abs_mul, abs_of_nonneg (show (0 : ℝ) ≤ 2 by norm_num)]
      exact mul_le_mul_of_nonneg_left hb (by positivity)
    _ = 2 * (|e| * vecNorm p) * (A * (|w| * vecNorm q)) := by ring
    _ ≤ nu * (|e| * vecNorm p) ^ 2 + (A * (|w| * vecNorm q)) ^ 2 / nu := by
      have h := sq_nonneg (nu * (|e| * vecNorm p) - A * (|w| * vecNorm q))
      apply (mul_le_mul_iff_right₀ hnu).1
      rw [mul_add, mul_div_cancel₀ _ hnu.ne']
      nlinarith only [h]
    _ = _ := by
      rw [mul_pow, mul_pow, mul_pow, sq_abs, sq_abs, vecNorm_sq_eq_vecNormSq, vecNorm_sq_eq_vecNormSq]
      ring

/-- Testing the discounted homogeneous equation with the square cutoff times
the solution gives the absorption constant (A^2/
u). -/
theorem containment_cutoff_mass_le (hU : IsOpenBoundedConvexDomain U)
    {nu lam A : ℝ} (hnu : 0 < nu)
    {a : CoeffField d} {u : H1Function U}
    (hu : IsScalarForcedWeakSolution a U (fun x => -(lam * u.toFun x)) u)
    (ha : ∀ x ∈ U, matrixOperatorNorm (a x) ≤ A)
    (hquad : ∀ x ∈ U, ∀ p, vecDot (matVecMul (a x) p) p = nu * vecNormSq p)
    {eta : Vec d → ℝ} (heta : ContDiff ℝ (⊤ : ℕ∞) eta)
    (hetaC : HasCompactSupport eta) (hetaU : tsupport eta ⊆ U) :
    lam * (∫ x in U, eta x ^ 2 * u.toFun x ^ 2) ≤ A ^ 2 / nu *
      ∫ x in U, u.toFun x ^ 2 * vecNormSq (fun i => (fderiv ℝ eta x) (basisVec i)) := by
  let D (x : Vec d) (i : Fin d) : ℝ := (fderiv ℝ eta x) (basisVec i)
  have hD (i : Fin d) : MemLp (fun x => D x i) ∞ (volumeMeasureOn U) :=
    (((heta.continuous_fderiv (by simp)).clm_apply continuous_const).memLp_of_hasCompactSupport
      (hetaC.fderiv_apply (𝕜 := ℝ) (basisVec i))).restrict U
  have hDsq : MemLp (fun x => vecNormSq (D x)) ∞ (volumeMeasureOn U) := by
    change MemLp (fun x => ∑ i : Fin d, D x i * D x i) ∞ (volumeMeasureOn U)
    apply memLp_finsetSum
    intro i _
    exact (hD i).fun_mul (hD i)
  have hcut : Integrable (fun x => u.toFun x ^ 2 * vecNormSq (D x)) (volumeMeasureOn U) :=
    integrable_sq_mul_memLpTop hDsq
  let cross (x : Vec d) :=
    2 * eta x * u.toFun x * vecDot (matVecMul (a x) (u.grad x)) (D x)
  let energy (x : Vec d) :=
    eta x ^ 2 * vecDot (matVecMul (a x) (u.grad x)) (u.grad x) + cross x
  have henergy : (∫ x in U, energy x) = -lam * (∫ x in U, eta x ^ 2 * u.toFun x ^ 2) := by
    rw [← integral_const_mul]
    exact (weightedEnergy_identity hu heta
      (isAdmissibleMultiplier_sq_of_tsupport_subset hU u heta hetaC hetaU)).trans
        (integral_congr_ae (Filter.Eventually.of_forall fun x => by ring))
  have hpoint : ∀ᵐ x ∂volumeMeasureOn U,
      -energy x ≤ A ^ 2 / nu * (u.toFun x ^ 2 * vecNormSq (D x)) := by
    filter_upwards [ae_restrict_mem hU.isOpen.measurableSet] with x hx
    have hc := containment_cutoff_absorption hnu (ha x hx) (u.grad x) (D x)
      (e := eta x) (w := u.toFun x)
    dsimp only [energy, cross]
    rw [hquad x hx]
    linarith only [hc]
  have hmono : (∫ x in U, -energy x) ≤
      ∫ x in U, A ^ 2 / nu * (u.toFun x ^ 2 * vecNormSq (D x)) := by
    by_cases h : Integrable energy (volumeMeasureOn U)
    · exact integral_mono_ae h.neg (hcut.const_mul _) hpoint
    · rw [integral_neg, integral_undef h, neg_zero]
      exact integral_nonneg (fun x => by
        exact mul_nonneg (div_nonneg (sq_nonneg _) hnu.le)
          (mul_nonneg (sq_nonneg _) (vecNormSq_nonneg _)))
  rw [integral_neg, henergy, integral_const_mul, neg_mul, neg_neg] at hmono
  exact hmono

end SpontaneousStochasticity.Contain
