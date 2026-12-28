module

public import SpontaneousStochasticity.Riesz.ProjectedShellMoment
public import SpontaneousStochasticity.Riesz.MultiplierReality
import Algsuperdiff.Section3.Provider.Stream.OriginConcentration

/-! # The prescribed energy in spectral coordinates -/

public section

namespace SpontaneousStochasticity.Sharp.Spectrum

open Homogenization Homogenization.Book.Ch02 MeasureTheory Riesz
open Algsuperdiff.Frozen.Assumptions
open scoped ENNReal InnerProductSpace

noncomputable section

variable {d : ℕ} {γ cstar : ℝ} {P : ProbabilityMeasure (ShellSequence d)}

/-- Squared Euclidean norms add over the complex embeddings of real coordinates. -/
theorem sum_norm_sq_complexCoordinate (F : Lp (HilbertVec d) 2 P.toMeasure) :
    ∑ a : Fin d, ‖rieszComplexCoordinate a F‖ ^ 2 = ‖F‖ ^ 2 := by
  have hc (a : Fin d) : ‖rieszComplexCoordinate a F‖ ^ 2 =
      ∫ j, (F j a) ^ 2 ∂P.toMeasure := by
    let g := rieszComplexCoordinate a F
    change ‖g‖ ^ 2 = _
    calc
      _ = (⟪g, g⟫_ℂ).re := by
        rw [inner_self_eq_norm_sq_to_K]
        change ‖g‖ ^ 2 = RCLike.re ((‖g‖ : ℂ) ^ 2)
        exact (RCLike.re_ofReal_pow (K := ℂ) ‖g‖ 2).symm
      _ = ∫ j, (⟪g j, g j⟫_ℂ).re ∂P.toMeasure := by
        rw [L2.inner_def]
        exact (integral_re (𝕜 := ℂ) (L2.integrable_inner (𝕜 := ℂ) g g)).symm
      _ = _ := by
        apply integral_congr_ae
        filter_upwards [ae_rieszComplexCoordinate a F] with j hj
        change (⟪rieszComplexCoordinate a F j, rieszComplexCoordinate a F j⟫_ℂ).re = _
        rw [hj, inner_self_eq_norm_sq_to_K, Complex.norm_real, Real.norm_eq_abs]
        change RCLike.re (((|(F j) a| : ℝ) : ℂ) ^ 2) = _
        exact (RCLike.re_ofReal_pow (K := ℂ) |F j a| 2).trans (sq_abs _)
  simp_rw [hc]
  rw [← integral_finsetSum]
  · rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    apply integral_congr_ae
    filter_upwards with j
    rw [real_inner_self_eq_norm_sq, HilbertVec.norm_sq_eq_sum_sq]
  · intro a _
    have h := (Lp.memLp (rieszComplexCoordinate a F)).integrable_norm_rpow (by norm_num) (by norm_num)
    refine h.congr ?_
    filter_upwards [ae_rieszComplexCoordinate a F] with j hj
    rw [hj, Complex.norm_real, ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs, sq_abs]

/-- Every basis direction is a unit vector for the Euclidean norm. -/
theorem basis_vecNorm_eq_one (i : Fin d) : vecNorm (basisVec i) = 1 := by
  have hsq : vecNorm (basisVec i) ^ 2 = 1 := by
    rw [vecNorm_sq_eq_vecNormSq, vecNormSq_basisVec]
  nlinarith [vecNorm_nonneg (basisVec i)]

/-- The complex coordinates of the shell forcing are the literal matrix entries. -/
theorem ae_column_coordinate (hP : ShellLaw d γ cstar P) (a i : Fin d) :
    (rieszComplexCoordinate a (shellForcingL2 hP 0 (basisVec i)
      (basis_vecNorm_eq_one i)) : ShellSequence d → ℂ) =ᵐ[P.toMeasure]
        fun j => (j 0 0 a i : ℂ) := by
  filter_upwards [ae_rieszComplexCoordinate a (shellForcingL2 hP 0 (basisVec i)
      (basis_vecNorm_eq_one i)),
    ae_shellForcingL2 hP 0 (basisVec i) (basis_vecNorm_eq_one i)] with j h₁ h₂
  rw [h₁, h₂]
  change ((matVecMul (j 0 0) (basisVec i)) a : ℂ) = _
  congr 1
  simp [matVecMul, basisVec_apply]

/-- The non-degeneracy constant is the sum of the energies of the projected
complex coordinates of the level-zero shell. -/
theorem projected_column_energy (hP : ShellLaw d γ cstar P) (i : Fin d) :
    (∑ a : Fin d, ‖shellGradientMultiplier hP
      (fun j => rieszComplexCoordinate j (shellForcingL2 hP 0 (basisVec i)
        (basis_vecNorm_eq_one i))) a‖ ^ 2) = cstar * Real.log 3 := by
  simp_rw [← rieszComplexCoordinate_shellPotentialProjection]
  rw [sum_norm_sq_complexCoordinate,
    shellPotentialProjection_shellForcing_norm_sq_eq]
  simp

end
end SpontaneousStochasticity.Sharp.Spectrum
