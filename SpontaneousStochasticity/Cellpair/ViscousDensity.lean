module

public import Homogenization.Book.Ch02.Block
public import Homogenization.CoarseGraining.BlockFormalism.Structures
public import Homogenization.Book.Ch02.Theorems.MatrixOperatorNorm
import Homogenization.CoarseGraining.BlockFormalism.MatrixIdentities
import Homogenization.CoarseGraining.ThetaEllipticity
import Algsuperdiff.Section3.Provider.Diffusivity.ApproximateRecurrence.CoarseGaugeCoeffField

/-! # The unhalved pointwise viscous energy in §10 -/

public section

namespace SpontaneousStochasticity.Cellpair

open Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Section3.Provider.Diffusivity.ApproximateRecurrence

/-- At viscosity `ν`, the doubled energy is `ν|p|² + ν⁻¹|q-kp|²`. The
same formula handles the reverse stream by taking `k` to be its negative. -/
theorem cellpair_viscous_quadratic {d : ℕ} {ν : ℝ} (hν : 0 < ν)
    {k : Mat d} (hk : matTranspose k = -k) (p q : Vec d) :
    blockVecDot (p, q)
        (blockMatVecMul (blockMatrixOfCoeff (ν • (1 : Mat d) + k)) (p, q)) =
      ν * vecNormSq p + ν⁻¹ * vecNormSq (q - matVecMul k p) := by
  have hs : symmPart (ν • (1 : Mat d) + k) = ν • (1 : Mat d) := by
    rw [symmPart_add_of_transpose_eq_neg hk]
    simp [symmPart_eq_smul_add_transpose, matTranspose, ← add_smul, smul_smul]
    congr 1
    ring
  have hsk : skewPart (ν • (1 : Mat d) + k) = k := by
    rw [skewPart_eq_smul_sub_transpose]
    have ht : matTranspose (ν • (1 : Mat d) + k) = ν • (1 : Mat d) - k := by
      simp only [matTranspose, Matrix.transpose_add, Matrix.transpose_smul, Matrix.transpose_one]
      rw [show Matrix.transpose k = -k from hk, sub_eq_add_neg]
    rw [ht]
    module
  have hi : ((ν • (1 : Mat d))⁻¹ : Mat d) = ν⁻¹ • (1 : Mat d) := by
    rw [nonsing_inv_smul _ hν.ne' (by simp : IsUnit (1 : Mat d).det)]
    simp
  rw [blockMatrixOfCoeff_quadratic_eq, hs, hsk, hi,
    vecDot_matVecMul_smul_one, vecDot_matVecMul_smul_one]

/-- At viscosities within a factor two, the pointwise energies compare in
both directions with factor two. -/
theorem cellpair_viscous_quadratic_compare {d : ℕ}
    {ν ν' : ℝ} (hν' : 0 < ν') (hlow : ν' / 2 ≤ ν) (hhigh : ν ≤ ν')
    {k : Mat d} (hk : matTranspose k = -k) (p q : Vec d) :
    let E := fun v : ℝ => blockVecDot (p, q)
      (blockMatVecMul (blockMatrixOfCoeff (v • (1 : Mat d) + k)) (p, q))
    E ν ≤ 2 * E ν' ∧ E ν' ≤ 2 * E ν := by
  dsimp only
  have hν : 0 < ν := (half_pos hν').trans_le hlow
  rw [cellpair_viscous_quadratic hν hk, cellpair_viscous_quadratic hν' hk]
  have hinv : ν⁻¹ ≤ 2 * ν'⁻¹ := by
    calc
      ν⁻¹ ≤ (ν' / 2)⁻¹ := inv_anti₀ (half_pos hν') hlow
      _ = 2 * ν'⁻¹ := by rw [inv_div, div_eq_mul_inv]
  have hgrad := vecNormSq_nonneg p
  have hres := vecNormSq_nonneg (q - matVecMul k p)
  constructor
  · have hg := mul_le_mul_of_nonneg_right hhigh hgrad
    have hh := mul_le_mul_of_nonneg_right hinv hres
    have hpos := mul_nonneg hν'.le hgrad
    linarith only [hg, hh, hpos]
  · have hg := mul_le_mul_of_nonneg_right hlow hgrad
    have hh := mul_le_mul_of_nonneg_right (inv_anti₀ hν hhigh) hres
    have hpos := mul_nonneg (inv_nonneg.mpr hν.le) hres
    linarith only [hg, hh, hpos]

private theorem cellpair_vecNormSq_sub_le {d : ℕ} (u v : Vec d) {ε : ℝ} (hε : 0 < ε) :
    vecNormSq (u - v) ≤ (1 + ε) * vecNormSq u + (1 + ε⁻¹) * vecNormSq v := by
  simp only [vecNormSq, vecDot, Pi.sub_apply, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  apply (mul_le_mul_iff_right₀ hε).mp
  have he : ε * ε⁻¹ = 1 := mul_inv_cancel₀ hε.ne'
  have heq : ((1 + ε) * (u i * u i) + (1 + ε⁻¹) * (v i * v i)) * ε -
      ((u i - v i) * (u i - v i)) * ε = (ε * u i + v i) ^ 2 := by
    linear_combination (v i * v i) * he
  linarith only [sq_nonneg (ε * u i + v i), heq]

private theorem cellpair_perturb_energy_arithmetic {ν ε δ A B S T : ℝ}
    (hν : 0 < ν) (hε : 0 < ε) (hε1 : ε ≤ 1) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hS : 0 ≤ S) (hSδ : S ≤ δ ^ 2 * A) (hT : T ≤ (1 + ε) * B + (1 + ε⁻¹) * S) :
    ν * A + ν⁻¹ * T ≤ (1 + ε + 2 * δ ^ 2 / (ε * ν ^ 2)) * (ν * A + ν⁻¹ * B) := by
  have hεinv : 1 ≤ ε⁻¹ := (one_le_inv₀ hε).mpr hε1
  have hterm : (1 + ε⁻¹) * S ≤ 2 * ε⁻¹ * (δ ^ 2 * A) := by
    calc
      _ ≤ (2 * ε⁻¹) * S := mul_le_mul_of_nonneg_right (by linarith only [hεinv]) hS
      _ ≤ _ := mul_le_mul_of_nonneg_left hSδ (by positivity)
  have hc : 0 ≤ 2 * δ ^ 2 / (ε * ν ^ 2) := by positivity
  have hg : ν * A ≤ (1 + ε) * (ν * A) := by
    have := mul_nonneg hε.le (mul_nonneg hν.le hA)
    linarith
  have hmatch : ν⁻¹ * (2 * ε⁻¹ * (δ ^ 2 * A)) =
      (2 * δ ^ 2 / (ε * ν ^ 2)) * (ν * A) := by
    field_simp [hν.ne', hε.ne']
  have hprod := mul_le_mul_of_nonneg_left (hT.trans (add_le_add_right hterm _))
    (inv_nonneg.mpr hν.le)
  rw [mul_add, hmatch] at hprod
  have hrest := mul_nonneg hc (mul_nonneg (inv_nonneg.mpr hν.le) hB)
  calc
    _ ≤ (1 + ε) * (ν * A) + ((1 + ε) * (ν⁻¹ * B) +
        (2 * δ ^ 2 / (ε * ν ^ 2)) * (ν * A)) := by
      refine add_le_add hg (hprod.trans_eq ?_)
      ring
    _ ≤ _ := by
      linear_combination hrest

/-- Adding a skew matrix of operator norm at most `δ` changes the pointwise
viscous density by at most a fixed factor. The reverse bound is the same
estimate with the perturbation negated. -/
theorem cellpair_viscous_quadratic_perturb_le {d : ℕ} {ν ε δ : ℝ}
    (hν : 0 < ν) (hε : 0 < ε) (hε1 : ε ≤ 1) 
    {k H : Mat d} (hk : matTranspose k = -k) (hH : matTranspose H = -H)
    (hbound : matrixOperatorNorm H ≤ δ) (p q : Vec d) :
    blockVecDot (p, q)
        (blockMatVecMul (blockMatrixOfCoeff (ν • (1 : Mat d) + (k + H))) (p, q)) ≤
      (1 + ε + 2 * δ ^ 2 / (ε * ν ^ 2)) * blockVecDot (p, q)
        (blockMatVecMul (blockMatrixOfCoeff (ν • (1 : Mat d) + k)) (p, q)) := by
  have hs : matTranspose (k + H) = -(k + H) := by
    simp only [matTranspose, Matrix.transpose_add, neg_add_rev]
    rw [show Matrix.transpose k = -k from hk, show Matrix.transpose H = -H from hH]
    exact add_comm _ _
  rw [cellpair_viscous_quadratic hν hs, cellpair_viscous_quadratic hν hk]
  rw [add_matVecMul, ← sub_sub]
  have hHp := (vecNorm_matVecMul_le_matrixOperatorNorm_mul_vecNorm H p).trans
    (mul_le_mul_of_nonneg_right hbound (vecNorm_nonneg p))
  have hsquare := pow_le_pow_left₀ (vecNorm_nonneg _) hHp 2
  rw [mul_pow, vecNorm_sq_eq_vecNormSq, vecNorm_sq_eq_vecNormSq] at hsquare
  exact cellpair_perturb_energy_arithmetic hν hε hε1 (vecNormSq_nonneg p)
    (vecNormSq_nonneg _) (vecNormSq_nonneg _) hsquare (cellpair_vecNormSq_sub_le _ _ hε)

end SpontaneousStochasticity.Cellpair
