module

public import SpontaneousStochasticity.CoarseObservables.Variational
public import Homogenization.Book.Ch02.Theorems.MatrixOperatorNorm

/-! # Uniform ellipticity and variation of the pointwise doubled form -/

public section

namespace SpontaneousStochasticity.CoarseObservables

open Homogenization
open Homogenization.Book.Ch02 (matrixOperatorNorm matrixOperatorNorm_nonneg
  vecNorm_nonneg vecNorm_sq_eq_vecNormSq vecNorm_matVecMul_le_matrixOperatorNorm_mul_vecNorm
  vecNormSq_matVecMul_le_matrixOperatorNorm_sq_mul_vecNormSq abs_vecDot_le_vecNorm_mul_vecNorm)

variable {d : ℕ}

private theorem skew_action_sq_le (K : ℝ) (kappa : Mat d) (p : Vec d)
    (hK : matrixOperatorNorm kappa ≤ K) :
    vecNormSq (matVecMul kappa p) ≤ K ^ 2 * vecNormSq p :=
  (vecNormSq_matVecMul_le_matrixOperatorNorm_sq_mul_vecNormSq kappa p).trans
    (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (matrixOperatorNorm_nonneg kappa) hK 2) (vecNormSq_nonneg p))

/-- The positive lower and finite upper bounds depend only on the viscosity
and the radius of the coefficient ball. -/
theorem cutoff_block_quadratic_bounds (nu : ℝ) (hnu : 0 < nu) (K : ℝ) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ (kappa : Mat d),
      matTranspose kappa = -kappa → matrixOperatorNorm kappa ≤ K →
      ∀ p q : Vec d,
        let A := blockMatrixOfCoeff (nu • (1 : Mat d) + kappa)
        c * blockVecDot (p, q) (p, q) ≤ blockVecDot (p, q) (blockMatVecMul A (p, q)) ∧
        blockVecDot (p, q) (blockMatVecMul A (p, q)) ≤ C * blockVecDot (p, q) (p, q) := by
  let c₀ : ℝ := min nu nu⁻¹
  have hc₀ : 0 < c₀ := lt_min hnu (inv_pos.mpr hnu)
  let D : ℝ := 3 + 2 * K ^ 2
  have hD : 0 < D := by dsimp [D]; positivity
  let C := nu + 2 * nu⁻¹ * (1 + K ^ 2)
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨c₀ / D, C, div_pos hc₀ hD, hC, ?_⟩
  intro kappa hk hK p q
  dsimp only
  rw [cutoff_block_quadratic nu hnu kappa hk]
  change c₀ / D * (vecNormSq p + vecNormSq q) ≤
      nu * vecNormSq p + nu⁻¹ * vecNormSq (q - matVecMul kappa p) ∧
    nu * vecNormSq p + nu⁻¹ * vecNormSq (q - matVecMul kappa p) ≤
      C * (vecNormSq p + vecNormSq q)
  let u := matVecMul kappa p
  let r := q - u
  have hp := vecNormSq_nonneg p
  have hq := vecNormSq_nonneg q
  have hr := vecNormSq_nonneg r
  have hu : vecNormSq u ≤ K ^ 2 * vecNormSq p := skew_action_sq_le K kappa p hK
  have hqp : vecNormSq q ≤ 2 * (vecNormSq r + vecNormSq u) := by
    have e : q = r + u := (sub_add_cancel q u).symm
    exact e ▸ vecNormSq_add_le r u
  have hsmall : vecNormSq p + vecNormSq q ≤ D * (vecNormSq p + vecNormSq r) := by
    dsimp only [D]
    nlinarith only [hqp, hu, hp, hr, mul_nonneg (sq_nonneg K) hr]
  constructor
  · have hcD : (c₀ / D) * D = c₀ := div_mul_cancel₀ _ hD.ne'
    calc
      _ ≤ (c₀ / D) * (D * (vecNormSq p + vecNormSq r)) :=
        mul_le_mul_of_nonneg_left hsmall (div_pos hc₀ hD).le
      _ = c₀ * vecNormSq p + c₀ * vecNormSq r := by rw [← mul_assoc, hcD, mul_add]
      _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_right (min_le_left _ _) hp)
          (mul_le_mul_of_nonneg_right (min_le_right _ _) hr)
  · have hbig : vecNormSq r ≤ 2 * (vecNormSq q + K ^ 2 * vecNormSq p) :=
      (vecNormSq_sub_le q u).trans (mul_le_mul_of_nonneg_left (add_le_add (le_refl _) hu) (by norm_num))
    have hscaled := mul_le_mul_of_nonneg_left hbig (inv_nonneg.mpr hnu.le)
    dsimp only [C]
    nlinarith only [hscaled, mul_nonneg hnu.le hq,
      mul_nonneg (inv_nonneg.mpr hnu.le) hp,
      mul_nonneg (mul_nonneg (inv_nonneg.mpr hnu.le) (sq_nonneg K)) hq]

private theorem residual_energy_sub (p q : Vec d) (K : ℝ)
    (k₁ k₂ : Mat d) (h₁ : matrixOperatorNorm k₁ ≤ K) (h₂ : matrixOperatorNorm k₂ ≤ K) :
    |vecNormSq (q - matVecMul k₁ p) - vecNormSq (q - matVecMul k₂ p)| ≤
      (1 + 2 * K) * matrixOperatorNorm (k₁ - k₂) * (vecNormSq p + vecNormSq q) := by
  let u := matVecMul k₁ p
  let v := matVecMul k₂ p
  let w := matVecMul (k₁ - k₂) p
  let δ := matrixOperatorNorm (k₁ - k₂)
  have hw : w = u - v := sub_matVecMul k₁ k₂ p
  have hu : Homogenization.Book.Ch02.vecNorm u ≤ K * Homogenization.Book.Ch02.vecNorm p :=
    (vecNorm_matVecMul_le_matrixOperatorNorm_mul_vecNorm k₁ p).trans
      (mul_le_mul_of_nonneg_right h₁ (vecNorm_nonneg p))
  have hv : Homogenization.Book.Ch02.vecNorm v ≤ K * Homogenization.Book.Ch02.vecNorm p :=
    (vecNorm_matVecMul_le_matrixOperatorNorm_mul_vecNorm k₂ p).trans
      (mul_le_mul_of_nonneg_right h₂ (vecNorm_nonneg p))
  have hwNorm : Homogenization.Book.Ch02.vecNorm w ≤ δ * Homogenization.Book.Ch02.vecNorm p :=
    vecNorm_matVecMul_le_matrixOperatorNorm_mul_vecNorm (k₁ - k₂) p
  have hpol : vecNormSq (q - u) - vecNormSq (q - v) =
      vecDot w u + vecDot w v - 2 * vecDot w q := by
    rw [hw]
    simp only [vecNormSq, sub_eq_add_neg, vecDot_add_left, vecDot_neg_left,
      vecDot_add_right, vecDot_neg_right, vecDot_comm q u, vecDot_comm q v, vecDot_comm v u]
    ring
  change |vecNormSq (q - u) - vecNormSq (q - v)| ≤ _
  rw [hpol]
  calc
    _ ≤ |vecDot w u| + |vecDot w v| + |2 * vecDot w q| :=
      (abs_sub _ _).trans (add_le_add (abs_add_le ..) (le_refl _))
    _ ≤ (δ * Homogenization.Book.Ch02.vecNorm p) *
        (K * Homogenization.Book.Ch02.vecNorm p) +
        (δ * Homogenization.Book.Ch02.vecNorm p) *
        (K * Homogenization.Book.Ch02.vecNorm p) +
        2 * ((δ * Homogenization.Book.Ch02.vecNorm p) * Homogenization.Book.Ch02.vecNorm q) := by
      rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
      exact add_le_add (add_le_add
        ((abs_vecDot_le_vecNorm_mul_vecNorm w u).trans
          (mul_le_mul hwNorm hu (vecNorm_nonneg u) (mul_nonneg (matrixOperatorNorm_nonneg _) (vecNorm_nonneg p))))
        ((abs_vecDot_le_vecNorm_mul_vecNorm w v).trans
          (mul_le_mul hwNorm hv (vecNorm_nonneg v) (mul_nonneg (matrixOperatorNorm_nonneg _) (vecNorm_nonneg p)))))
        (mul_le_mul_of_nonneg_left ((abs_vecDot_le_vecNorm_mul_vecNorm w q).trans
          (mul_le_mul_of_nonneg_right hwNorm (vecNorm_nonneg q))) (by norm_num))
    _ ≤ _ := by
      rw [← vecNorm_sq_eq_vecNormSq, ← vecNorm_sq_eq_vecNormSq]
      have hδ : 0 ≤ δ := matrixOperatorNorm_nonneg _
      have hK : 0 ≤ K := (matrixOperatorNorm_nonneg k₁).trans h₁
      change _ ≤ (1 + 2 * K) * δ * _
      nlinarith only [
        mul_nonneg hδ (sq_nonneg (Homogenization.Book.Ch02.vecNorm p -
          Homogenization.Book.Ch02.vecNorm q)),
        mul_nonneg (mul_nonneg hδ hK) (sq_nonneg (Homogenization.Book.Ch02.vecNorm q))]

/-- At fixed viscosity, the quadratic forms differ by a constant times the
operator norm of the skew perturbation, uniformly on the same bounded ball. -/
theorem cutoff_block_quadratic_sub_le (nu : ℝ) (hnu : 0 < nu) (K : ℝ)
    (k₁ k₂ : Mat d) (hs₁ : matTranspose k₁ = -k₁) (hs₂ : matTranspose k₂ = -k₂)
    (h₁ : matrixOperatorNorm k₁ ≤ K) (h₂ : matrixOperatorNorm k₂ ≤ K) (p q : Vec d) :
    let A₁ := blockMatrixOfCoeff (nu • (1 : Mat d) + k₁)
    let A₂ := blockMatrixOfCoeff (nu • (1 : Mat d) + k₂)
    |blockVecDot (p, q) (blockMatVecMul A₁ (p, q)) -
        blockVecDot (p, q) (blockMatVecMul A₂ (p, q))| ≤
      (nu⁻¹ * (1 + 2 * K)) * matrixOperatorNorm (k₁ - k₂) * blockVecDot (p, q) (p, q) := by
  dsimp only
  rw [cutoff_block_quadratic nu hnu k₁ hs₁, cutoff_block_quadratic nu hnu k₂ hs₂]
  rw [add_sub_add_left_eq_sub, ← mul_sub, abs_mul, abs_of_nonneg (inv_nonneg.mpr hnu.le)]
  calc
    _ ≤ nu⁻¹ * ((1 + 2 * K) * matrixOperatorNorm (k₁ - k₂) *
        (vecNormSq p + vecNormSq q)) :=
      mul_le_mul_of_nonneg_left (residual_energy_sub p q K k₁ k₂ h₁ h₂) (inv_nonneg.mpr hnu.le)
    _ = _ := by change _ = _ * (vecNormSq p + vecNormSq q); ring

end SpontaneousStochasticity.CoarseObservables
