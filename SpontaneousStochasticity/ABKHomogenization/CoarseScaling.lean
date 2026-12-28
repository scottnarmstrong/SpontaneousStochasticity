module

public import Homogenization.CoarseGraining.Definitions
import Homogenization.CoarseGraining.ResponseIdentities.Foundations.Algebra
import SpontaneousStochasticity.CoarseObservables.CoarseMinimum

/-! # Amplitude scaling of the doubled minimum

For a load with zero flux component, multiplication of the coefficient by a
positive scalar transports competitors by multiplication of their flux by
the same scalar. This suffices to read the scalar annealed limit.
-/

public section

namespace SpontaneousStochasticity.ABKHomogenization

open Homogenization MeasureTheory

variable {d : ℕ}

private theorem coarseScaling_inv_smul {A : Mat d} {t : ℝ} (ht : t ≠ 0)
    (hA : IsUnit A.det) : (t • A)⁻¹ = t⁻¹ • A⁻¹ :=
  Matrix.inv_smul' A (Units.mk0 t ht) hA

private theorem coarseScaling_skewPart_smul (t : ℝ) (A : Mat d) :
    skewPart (t • A) = t • skewPart A := by
  ext i j
  simp [skewPart]
  ring

private theorem coarseScaling_ellipticMatrix {A : Mat d} {lam Lam t : ℝ}
    (ht : 0 < t) (hA : IsEllipticMatrix lam Lam A) :
    IsEllipticMatrix (t * lam) (t * Lam) (t • A) := by
  refine ⟨mul_pos ht hA.1, mul_le_mul_of_nonneg_left hA.2.1 ht.le, ?_, ?_⟩
  · intro p
    rw [smul_matVecMul, vecDot_smul_right, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hA.2.2.1 p) ht.le
  · intro p
    rw [coarseScaling_inv_smul ht.ne' (isUnit_det_of_isEllipticMatrix hA),
      smul_matVecMul, vecDot_smul_right, mul_inv, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hA.2.2.2 p) (inv_nonneg.mpr ht.le)

private theorem coarseScaling_ellipticField {U : Set (Vec d)}
    {a : CoeffField d} {lam Lam t : ℝ} (ht : 0 < t) (ha : IsEllipticFieldOn lam Lam U a) :
    IsEllipticFieldOn (t * lam) (t * Lam) U (fun x => t • a x) := by
  classical
  refine ⟨?_, fun x hx => coarseScaling_ellipticMatrix ht (ha.2 x hx)⟩
  apply measurable_pi_iff.mpr
  intro i
  apply measurable_pi_iff.mpr
  intro j
  have hm := (measurable_pi_iff.mp ((measurable_pi_iff.mp ha.1) i)) j
  convert (measurable_const (a := t)).mul hm using 1
  funext x
  by_cases hx : x ∈ U <;> simp [hx]

private def coarseScaling_flux (t : ℝ) (X : BlockState d) : BlockState d :=
  ⟨X.potential, fun x => t • X.flux x⟩

private theorem coarseScaling_admissible {U : Set (Vec d)} {p : Vec d} {X : BlockState d}
    (t : ℝ) (hX : IsBlockMuAdmissible U (p, 0) X) :
    IsBlockMuAdmissible U (p, 0) (coarseScaling_flux t X) := by
  refine ⟨hX.1, hX.2.1, ?_, ?_⟩
  · simp only [coarseScaling_flux, sub_zero]
    change MemVectorL2 U (t • X.flux)
    have h := hX.fluxCorrection_memL2
    simp only [sub_zero] at h
    exact h.const_smul t
  · intro phi
    simp only [coarseScaling_flux, sub_zero, vecDot_smul_left, integral_const_mul]
    have h := hX.isSolenoidalZeroNormalTrace phi
    simp only [sub_zero] at h
    rw [h, mul_zero]

private theorem coarseScaling_energy {a : CoeffField d} {t : ℝ} (ht : 0 < t)
    (X : BlockState d) (x : Vec d) (ha : IsUnit (symmPart (a x)).det) :
    blockEnergyDensity (fun y => t • a y) (coarseScaling_flux t X) x =
      t * blockEnergyDensity a X x := by
  simp only [blockEnergyDensity, BlockState.eval, coarseScaling_flux, blockCoeffField]
  rw [blockMatrixOfCoeff_quadratic_eq, blockMatrixOfCoeff_quadratic_eq, symmPart_smul,
    coarseScaling_skewPart_smul, coarseScaling_inv_smul ht.ne' ha, smul_matVecMul,
    smul_matVecMul, ← smul_sub, smul_matVecMul, matVecMul_smul, smul_smul,
    inv_mul_cancel₀ ht.ne', one_smul, vecDot_smul_right, vecDot_smul_left]
  ring

private theorem coarseScaling_average {U : Set (Vec d)} {a : CoeffField d} {lam Lam t : ℝ}
    (ht : 0 < t) (hU : MeasurableSet U) (ha : IsEllipticFieldOn lam Lam U a) (X : BlockState d) :
    volumeAverage U (blockEnergyDensity (fun y => t • a y) (coarseScaling_flux t X)) =
      t * volumeAverage U (blockEnergyDensity a X) := by
  have h : (∫ x in U, blockEnergyDensity (fun y => t • a y) (coarseScaling_flux t X) x) =
      ∫ x in U, t * blockEnergyDensity a X x := by
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem hU] with x hx
    exact coarseScaling_energy ht X x (isUnit_det_symmPart_of_isEllipticMatrix (ha.2 x hx))
  rw [volumeAverage, volumeAverage, h, integral_const_mul]
  ring

/-- The diagonal potential quadratic form is homogeneous in the amplitude
of the coefficient field. -/
theorem coarseBlockMatrix_potential_quadratic_smul [NeZero d] {U : Set (Vec d)} {a : CoeffField d}
    {lam Lam t : ℝ} (ht : 0 < t) (hU : IsOpen U) (hB : IsBoundedDomain U) (hne : U.Nonempty)
    (ha : IsEllipticFieldOn lam Lam U a) (p : Vec d) :
    blockVecDot (p, 0)
        (blockMatVecMul (coarseBlockMatrix U (fun x => t • a x)) (p, 0)) =
      t * blockVecDot (p, 0) (blockMatVecMul (coarseBlockMatrix U a) (p, 0)) := by
  let Q : BlockVec d := (p, 0)
  let a' : CoeffField d := fun x => t • a x
  let q := blockVecDot Q (blockMatVecMul (coarseBlockMatrix U a) Q)
  let q' := blockVecDot Q (blockMatVecMul (coarseBlockMatrix U a') Q)
  have hmin : IsLeast (muValueSet U Q a) (1 / 2 * q) :=
    CoarseObservables.cutoff_coarse_quadratic_isLeast_of_ae_elliptic hU hB hne
      Filter.EventuallyEq.rfl ha Q
  have hmin' : IsLeast (muValueSet U Q a') (1 / 2 * q') :=
    CoarseObservables.cutoff_coarse_quadratic_isLeast_of_ae_elliptic hU hB hne
      Filter.EventuallyEq.rfl (coarseScaling_ellipticField ht ha) Q
  obtain ⟨X, hX, hXmin⟩ := hmin.1
  obtain ⟨Y, hY, hYmin⟩ := hmin'.1
  have hforward : 1 / 2 * q' ≤ t * (1 / 2 * q) := by
    rw [hXmin, ← coarseScaling_average ht hU.measurableSet ha]
    exact hmin'.2 (muValueSet_mem (coarseScaling_admissible t hX))
  have hback : 1 / 2 * q ≤ t⁻¹ * (1 / 2 * q') := by
    rw [hYmin, ← coarseScaling_average (inv_pos.mpr ht) hU.measurableSet
      (coarseScaling_ellipticField ht ha)]
    have he : (fun x => t⁻¹ • a' x) = a := by
      funext x
      simp only [a', smul_smul, inv_mul_cancel₀ ht.ne', one_smul]
    rw [he]
    exact hmin.2 (muValueSet_mem (coarseScaling_admissible t⁻¹ hY))
  have hback' := mul_le_mul_of_nonneg_left hback ht.le
  rw [← mul_assoc t t⁻¹, mul_inv_cancel₀ ht.ne', one_mul] at hback'
  change q' = t * q
  exact le_antisymm (by linarith only [hforward]) (by linarith only [hback'])

end SpontaneousStochasticity.ABKHomogenization
