module

public import Homogenization.CoarseGraining.Definitions
import SpontaneousStochasticity.CoarseObservables.BoundedZeroTrace
import Homogenization.CoarseGraining.MuRecovery.RecoveryPackages
import Homogenization.CoarseGraining.MuAdmissibility
import Homogenization.CoarseGraining.CoarseBounds.AeBridge
import Homogenization.CoarseGraining.SharpBlockBounds.DiagonalSandwich
import SpontaneousStochasticity.CoarseObservables.MatrixContinuity

/-! # The coarse matrix is the attained energy minimum on bounded open domains -/

public section

namespace SpontaneousStochasticity.CoarseObservables

open Homogenization MeasureTheory
open scoped ENNReal Matrix.Norms.Elementwise

variable {d : ℕ} [NeZero d] {U : Set (Vec d)}

private theorem cutoff_bounded_mu_realization (hU : IsOpen U) (hB : IsBoundedDomain U)
    [IsFiniteMeasure (volumeMeasureOn U)] {a : CoeffField d} {lam Lam : ℝ}
    (hEll : IsEllipticFieldOn lam Lam U a) (hvol : 0 < (volume U).toReal) :
    ∃ R : PotentialSolenoidalL2RecoveryData U,
      ∀ P : BlockVec d, Mu U P a =
        (R.toMuHilbertRealization (R.toMuOperatorSystemDataOfIsEllipticFieldOn hEll hvol)).muCandidate P := by
  let R := potentialSolenoidalL2RecoveryData_ofSubmoduleClosures_of_potentialZeroTraceClosureRealization
    (cutoff_zeroTraceClosureRealization hU hB)
  let Rc := R.toMuCorrectionSpaceRecoveryData
  let system := R.toMuOperatorSystemDataOfIsEllipticFieldOn hEll hvol
  let H := R.toMuHilbertRealization system
  refine ⟨R, fun P => ?_⟩
  have hLower (X : BlockState d) (hX : IsBlockMuAdmissible U P X) :
      H.muCandidate P ≤ blockEnergyAverage U a X := by
    let Y := hX.toCorrectionFieldDataOfAdmissible
    have hmem : Y.toHilbertBlockL2 ∈ H.correctionSpace.correctionSpace :=
      R.toPotentialSolenoidalL2Data.toMuCorrectionSpaceData.mem_correctionSpace
        Y.potential_memL2 Y.flux_memL2 Y.isPotentialZeroTrace Y.isSolenoidalZeroNormalTrace
    have hcorr : toHilbertBlockL2OfBlockField (U := U) hX.memBlockL2_eval -
        H.constantField P ∈ H.correctionSpace.correctionSpace := by
      rw [hX.toHilbertBlockL2OfBlockField_eq_blockVecToHilbertBlockL2Const_add]
      change blockVecToHilbertBlockL2Const P + Y.toHilbertBlockL2 -
        blockVecToHilbertBlockL2Const P ∈ H.correctionSpace.correctionSpace
      simpa only [add_sub_cancel_left] using hmem
    calc
      _ ≤ quadraticEnergy (energyBilinOfOperator system.toMuOperatorRealization.operator)
          (toHilbertBlockL2OfBlockField (U := U) hX.memBlockL2_eval) :=
        H.muCandidate_le_quadraticEnergy P _ hcorr
      _ = _ := system.toMuOperatorRealization.quadraticEnergy_eq_blockEnergyAverage_of_blockState
        hX.memBlockL2_eval
  have hz : IsBlockMuAdmissible U P (Rc.recoveredField system P) :=
    Rc.recoveredField_admissible system P
  have he : blockEnergyAverage U a (Rc.recoveredField system P) = H.muCandidate P := by
    rw [← Rc.affineField_correctionPart system P]
    exact Rc.blockEnergyAverage_affineField_correctionPart_eq_muCandidate system P
  have hBdd : BddBelow (muValueSet U P a) := by
    refine ⟨H.muCandidate P, ?_⟩
    rintro _ ⟨X, hX, rfl⟩
    exact hLower X hX
  exact le_antisymm ((csInf_le hBdd (muValueSet_mem hz)).trans_eq he)
    (le_Mu_of_forall_isBlockMuAdmissible hLower)

/-- On a bounded open domain the coarse quadratic form is the attained
minimum. This includes the Lipschitz domains used in the paper. The
ellipticity certificate may use any representative a.e. on the domain. -/
theorem cutoff_coarse_quadratic_isLeast_of_ae_elliptic (hU : IsOpen U) (hB : IsBoundedDomain U)
    (hne : U.Nonempty) {a b : CoeffField d} (hab : a =ᵐ[volumeMeasureOn U] b)
    {lam Lam : ℝ} (hb : IsEllipticFieldOn lam Lam U b) (P : BlockVec d) :
    IsLeast (muValueSet U P a)
      ((1 / 2 : ℝ) * blockVecDot P (blockMatVecMul (coarseBlockMatrix U a) P)) := by
  let : IsFiniteMeasure (volumeMeasureOn U) := hB.isFiniteMeasure_restrict_volume
  have hvol : 0 < (volume U).toReal :=
    ENNReal.toReal_pos (hU.measure_pos volume hne).ne' hB.volume_lt_top.ne
  obtain ⟨R, hR⟩ := cutoff_bounded_mu_realization hU hB hb hvol
  let system := R.toMuOperatorSystemDataOfIsEllipticFieldOn hb hvol
  have hcompat := R.muRecoveryCompatibilityData_of_isEllipticFieldOn_of_mu_eq_muCandidate hb hvol hR
  let F := R.toLinearMuMinimizerFamily system hcompat
  have hq := R.mu_eq_half_blockVecDot_coarseBlockMatrix system hcompat P
  have hz : blockEnergyAverage U b (F.field P) = Mu U P b := (F.realizes P).symm
  have he (X : BlockState d) :
      volumeAverage U (blockEnergyDensity a X) = volumeAverage U (blockEnergyDensity b X) := by
    unfold volumeAverage
    congr 1
    apply integral_congr_ae
    filter_upwards [hab] with x hx
    simp only [blockEnergyDensity, blockCoeffField, hx]
  have hset : muValueSet U P a = muValueSet U P b := by
    ext x
    constructor
    · rintro ⟨X, hX, rfl⟩
      exact ⟨X, hX, he X⟩
    · rintro ⟨X, hX, rfl⟩
      exact ⟨X, hX, (he X).symm⟩
  rw [hset, coarseBlockMatrix_congr_of_ae_eq hab, ← hq]
  refine ⟨⟨F.field P, F.admissible P, hz.symm⟩, ?_⟩
  rintro _ ⟨X, hX, rfl⟩
  apply csInf_le _ (muValueSet_mem hX)
  refine ⟨0, ?_⟩
  rintro _ ⟨Y, _, rfl⟩
  have hn : 0 ≤ᵐ[volumeMeasureOn U] blockEnergyDensity b Y := by
    filter_upwards [ae_restrict_mem hU.measurableSet] with x hx
    have hh := blockMatrixOfCoeff_coercive_of_isEllipticMatrix (hb.2 x hx) (Y.eval x)
    have hmat : 0 ≤ blockVecDot (Y.eval x)
        (blockMatVecMul (blockMatrixOfCoeff (b x)) (Y.eval x)) :=
      (mul_nonneg (by have := hb.2 x hx |>.1; positivity)
        (add_nonneg (vecNormSq_nonneg _) (vecNormSq_nonneg _))).trans hh
    exact mul_nonneg (by norm_num) hmat
  exact mul_nonneg (by positivity) (integral_nonneg_of_ae hn)

/-- The two coarse quadratic forms in the doubled response dominate the
cross term on every bounded open domain. -/
theorem cutoff_doubled_coarse_quadratic_nonneg (hU : IsOpen U) (hB : IsBoundedDomain U)
    (hne : U.Nonempty) {a b : CoeffField d} (hab : a =ᵐ[volumeMeasureOn U] b)
    {lam Lam : ℝ} (hb : IsEllipticFieldOn lam Lam U b) (P Q : BlockVec d) :
    0 ≤ (1 / 2 : ℝ) * blockVecDot P (blockMatVecMul (coarseBlockMatrix U a) P) +
      (1 / 2 : ℝ) * blockVecDot Q (blockMatVecMul (coarseStarredBlockMatrixInv U a) Q) -
        blockVecDot P Q := by
  let : IsFiniteMeasure (volumeMeasureOn U) := hB.isFiniteMeasure_restrict_volume
  have hvol : 0 < (volume U).toReal :=
    ENNReal.toReal_pos (hU.measure_pos volume hne).ne' hB.volume_lt_top.ne
  rw [coarseStarredBlockMatrixInv_eq_blockReflect, coarseBlockMatrix_congr_of_ae_eq hab,
    blockVecDot_blockMatVecMul_blockReflect]
  obtain ⟨X, hX, hXe⟩ :=
    (cutoff_coarse_quadratic_isLeast_of_ae_elliptic hU hB hne .rfl hb P).1
  obtain ⟨Y, hY, hYe⟩ :=
    (cutoff_coarse_quadratic_isLeast_of_ae_elliptic hU hB hne .rfl hb (Q.2, Q.1)).1
  let T : BlockState d := ⟨X.potential, Y.flux⟩
  let S : BlockState d := ⟨Y.potential, X.flux⟩
  have hT : IsBlockMuAdmissible U (P.1, Q.1) T := ⟨hX.1, hX.2.1, hY.2.2.1, hY.2.2.2⟩
  have hS : IsBlockMuAdmissible U (Q.2, P.2) S := ⟨hY.1, hY.2.1, hX.2.2.1, hX.2.2.2⟩
  have hPair {Z : BlockState d} {R : BlockVec d} (hZ : IsBlockMuAdmissible U R Z) :
      volumeAverage U (fun x => vecDot (Z.potential x) (Z.flux x)) = vecDot R.1 R.2 :=
    hZ.average_pairing_of_integral_eq_zero hZ.2.1.integral_eq_zero
      (hZ.2.2.2.integral_eq_zero ⟨hU.measurableSet, hB⟩) hvol.ne'
  have hcross : ∀ᵐ x ∂volumeMeasureOn U,
      vecDot (T.potential x) (T.flux x) + vecDot (S.potential x) (S.flux x) ≤
        blockEnergyDensity b X x + blockEnergyDensity b Y x := by
    filter_upwards [ae_restrict_mem hU.measurableSet] with x hx
    have h := block_fenchel (hb.2 x hx) (X.eval x) (Y.flux x, Y.potential x)
    rw [blockVecDot_blockMatVecMul_blockReflect] at h
    change 2 * (vecDot (X.potential x) (Y.flux x) + vecDot (X.flux x) (Y.potential x)) -
      blockVecDot (Y.eval x) (blockMatVecMul (blockMatrixOfCoeff (b x)) (Y.eval x)) ≤
      blockVecDot (X.eval x) (blockMatVecMul (blockMatrixOfCoeff (b x)) (X.eval x)) at h
    simp only [blockEnergyDensity, blockCoeffField]
    change vecDot (X.potential x) (Y.flux x) + vecDot (Y.potential x) (X.flux x) ≤ _
    rw [vecDot_comm (Y.potential x) (X.flux x)]
    linarith
  have hle := integral_mono_ae (hT.pairingIntegrable.add hS.pairingIntegrable)
    ((blockEnergyDensity_integrableOn_of_memBlockL2_of_isEllipticFieldOn hX.memBlockL2_eval hb).add
      (blockEnergyDensity_integrableOn_of_memBlockL2_of_isEllipticFieldOn hY.memBlockL2_eval hb)) hcross
  have hle' := mul_le_mul_of_nonneg_left hle (inv_nonneg.2 hvol.le)
  change (volume U).toReal⁻¹ *
      (∫ x in U, vecDot (T.potential x) (T.flux x) + vecDot (S.potential x) (S.flux x)) ≤
    (volume U).toReal⁻¹ * (∫ x in U, blockEnergyDensity b X x + blockEnergyDensity b Y x) at hle'
  rw [integral_add hT.pairingIntegrable hS.pairingIntegrable,
    integral_add (blockEnergyDensity_integrableOn_of_memBlockL2_of_isEllipticFieldOn hX.memBlockL2_eval hb)
      (blockEnergyDensity_integrableOn_of_memBlockL2_of_isEllipticFieldOn hY.memBlockL2_eval hb),
    mul_add, mul_add] at hle'
  change volumeAverage U (fun x => vecDot (T.potential x) (T.flux x)) +
    volumeAverage U (fun x => vecDot (S.potential x) (S.flux x)) ≤
      volumeAverage U (blockEnergyDensity b X) + volumeAverage U (blockEnergyDensity b Y) at hle'
  rw [hPair hT, hPair hS, ← hXe, ← hYe, vecDot_comm Q.2 P.2] at hle'
  exact sub_nonneg.mpr hle'

omit [NeZero d] in
private theorem cutoffLinf_elliptic_representative (hU : MeasurableSet U)
    (nu : {r : ℝ // 0 < r}) (k : Lp (Mat d) ∞ (volumeMeasureOn U))
    (hk : ∀ᵐ x ∂volumeMeasureOn U, matTranspose (k x) = -k x) :
    ∃ b : CoeffField d, (fun x => (nu : ℝ) • (1 : Mat d) + k x) =ᵐ[volumeMeasureOn U] b ∧
      ∃ Lam, IsEllipticFieldOn (nu : ℝ) Lam U b := by
  have hnorm := ae_le_lpNorm_exponent_top (Lp.memLp k)
  have he : lpNorm (fun x => k x) ∞ (volumeMeasureOn U) = ‖k‖ := by
    rw [← toReal_eLpNorm, Lp.norm_def]
  have hm : Measurable (fun x => k x) := by
    refine Measurable.of_eval fun i => Measurable.of_eval fun j => ?_
    have hc : Continuous (fun A : Mat d => A i j) :=
      (continuous_apply j).comp (continuous_apply i)
    exact (hc.comp_stronglyMeasurable (Lp.stronglyMeasurable k)).measurable
  obtain ⟨r, hr, Lam, hEll⟩ := cutoff_coeff_elliptic_representative
    hU nu nu.2 ‖k‖ (norm_nonneg k) hm
      (hk.and (he ▸ hnorm))
  exact ⟨_, hr.mono (fun x hx => congrArg (fun c : Mat d => (nu : ℝ) • (1 : Mat d) + c) hx),
    Lam, hEll⟩

/-- The coarse matrix and its reflected inverse define the attained minimum
and a nonnegative doubled response for every L-infinity skew coefficient. -/
theorem cutoffLinf_coarse_minimum_and_doubled_response (hU : IsOpen U) (hB : IsBoundedDomain U)
    (hne : U.Nonempty) (nu : {r : ℝ // 0 < r}) (k : Lp (Mat d) ∞ (volumeMeasureOn U))
    (hk : ∀ᵐ x ∂volumeMeasureOn U, matTranspose (k x) = -k x) :
    let a : CoeffField d := fun x => (nu : ℝ) • (1 : Mat d) + k x
    (∀ P, IsLeast (muValueSet U P a)
      ((1 / 2 : ℝ) * blockVecDot P (blockMatVecMul (coarseBlockMatrix U a) P))) ∧
    (∀ P Q, 0 ≤ (1 / 2 : ℝ) * blockVecDot P (blockMatVecMul (coarseBlockMatrix U a) P) +
      (1 / 2 : ℝ) * blockVecDot Q (blockMatVecMul (coarseStarredBlockMatrixInv U a) Q) - blockVecDot P Q) := by
  obtain ⟨_, hab, _, hEll⟩ := cutoffLinf_elliptic_representative hU.measurableSet nu k hk
  exact ⟨cutoff_coarse_quadratic_isLeast_of_ae_elliptic hU hB hne hab hEll,
    cutoff_doubled_coarse_quadratic_nonneg hU hB hne hab hEll⟩

end SpontaneousStochasticity.CoarseObservables
