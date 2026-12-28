module

public import SpontaneousStochasticity.CoarseObservables.EnergyComparison
public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Algsuperdiff.Section3.Cutoff.Ellipticity
import Homogenization.CoarseGraining.CoarseBounds.AeBridge

/-! # Continuity on the L-infinity space of skew coefficients -/

public section

namespace SpontaneousStochasticity.CoarseObservables

open Homogenization MeasureTheory Filter Algsuperdiff.Section3
open Homogenization.Book.Ch02 (matrixOperatorNorm
  matrixOperatorNorm_le_matrixOperatorNorm_add_sum_abs_sub_entries matrixOperatorNorm_zero)
open scoped ENNReal Matrix.Norms.Elementwise Topology

variable {d : ℕ}

/-- The operator norm is controlled by the entrywise uniform norm in the
fixed finite dimension. -/
theorem cutoff_operatorNorm_le_entrywise (A : Mat d) :
    matrixOperatorNorm A ≤ (d : ℝ) ^ 2 * ‖A‖ := by
  calc
    _ ≤ ∑ i : Fin d, ∑ j : Fin d, |A i j| := by
      simpa only [matrixOperatorNorm_zero, Matrix.zero_apply, sub_zero, zero_add] using
        matrixOperatorNorm_le_matrixOperatorNorm_add_sum_abs_sub_entries A 0
    _ ≤ ∑ _i : Fin d, ∑ _j : Fin d, ‖A‖ := by
      refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
      simpa only [Real.norm_eq_abs] using Matrix.norm_entry_le_entrywise_sup_norm (i := i) (j := j) A
    _ = _ := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

/-- A positive scalar symmetric part and bounded skew part admit the
coefficient to the nonsymmetric ellipticity carrier. -/
theorem cutoff_ellipticMatrix (nu : ℝ) (hnu : 0 < nu) (K : ℝ)
    (k : Mat d) (hs : matTranspose k = -k) (hn : ‖k‖ ≤ K) :
    IsEllipticMatrix nu (((d : ℝ) * (d : ℝ) * (nu + K) ^ 2 + nu ^ 2) / nu)
      (nu • (1 : Mat d) + k) := by
  apply Cutoff.isEllipticMatrix_of_symmPart_and_entry_bound hnu
  · rw [symmPart_eq_smul_add_transpose]
    have ht : matTranspose (nu • (1 : Mat d) + k) = nu • (1 : Mat d) - k := by
      change Matrix.transpose (nu • (1 : Mat d) + k) = _
      rw [Matrix.transpose_add, Matrix.transpose_smul, Matrix.transpose_one]
      rw [show Matrix.transpose (k) = -k from hs, sub_eq_add_neg]
    rw [ht]
    ext i j
    simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply, smul_eq_mul]
    ring
  · intro i j
    rw [Matrix.add_apply]
    have hi : |(nu • (1 : Mat d)) i j| ≤ nu := by
      by_cases hij : i = j
      · subst j
        simp [Matrix.smul_apply, abs_of_nonneg hnu.le]
      · simpa [Matrix.smul_apply, hij] using hnu.le
    have hj : |k i j| ≤ K := by
      simpa only [Real.norm_eq_abs] using
        (Matrix.norm_entry_le_entrywise_sup_norm (i := i) (j := j) (k)).trans hn
    exact (abs_add_le _ _).trans (add_le_add hi hj)

/-- A bounded a.e. skew field has a pointwise elliptic representative. -/
theorem cutoff_coeff_elliptic_representative {U : Set (Vec d)}
    (hU : MeasurableSet U) (nu : ℝ) (hnu : 0 < nu) (K : ℝ) (hK : 0 ≤ K)
    {k : CoeffField d} (hk : Measurable k)
    (hskew : ∀ᵐ x ∂volumeMeasureOn U, matTranspose (k x) = -k x ∧ ‖k x‖ ≤ K) :
    ∃ r : CoeffField d, k =ᵐ[volumeMeasureOn U] r ∧
      ∃ Lam, IsEllipticFieldOn nu Lam U (fun x => nu • (1 : Mat d) + r x) := by
  classical
  let G := {x : Vec d | matTranspose (k x) = -k x ∧ ‖k x‖ ≤ K}
  have hG : MeasurableSet G := by
    have hentry (i j : Fin d) : Measurable (fun x => k x i j) :=
      hk.eval.eval
    have hs : MeasurableSet {x : Vec d | matTranspose (k x) = -k x} := by
      rw [show {x : Vec d | matTranspose (k x) = -k x} =
          ⋂ i : Fin d, ⋂ j : Fin d, {x : Vec d | k x j i = -k x i j} by
        ext x
        simp only [Set.mem_ofPred_eq, Set.mem_iInter]
        exact Matrix.ext_iff.symm]
      exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun j =>
        measurableSet_eq_fun (hentry j i) (hentry i j).neg
    have hn : MeasurableSet {x : Vec d | ‖k x‖ ≤ K} := by
      rw [show {x : Vec d | ‖k x‖ ≤ K} =
          ⋂ i : Fin d, ⋂ j : Fin d, {x : Vec d | ‖k x i j‖ ≤ K} by
        ext x
        simp only [Set.mem_ofPred_eq, Set.mem_iInter, Matrix.norm_le_iff hK]]
      exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun j =>
        measurableSet_le (hentry i j).norm measurable_const
    exact hs.inter hn
  let r := G.piecewise k (fun _ => 0)
  have hr : Measurable r := hk.piecewise hG measurable_const
  have hrskew (x : Vec d) : matTranspose (r x) = -r x ∧ ‖r x‖ ≤ K := by
    by_cases hx : x ∈ G
    · rw [show r x = k x from Set.piecewise_eq_of_mem G _ _ hx]
      exact hx
    · simp only [r, Set.piecewise_eq_of_notMem G _ _ hx, matTranspose, Matrix.transpose_zero,
        neg_zero, norm_zero, true_and, hK]
  refine ⟨r, ?_, ((d : ℝ) * (d : ℝ) * (nu + K) ^ 2 + nu ^ 2) / nu, ?_⟩
  · filter_upwards [hskew] with x hx
    exact (Set.piecewise_eq_of_mem G _ _ hx).symm
  · constructor
    · refine Measurable.of_eval fun i => Measurable.of_eval fun j => ?_
      change Measurable (fun x => if x ∈ U then (nu • (1 : Mat d) + r x) i j else 0)
      simp only [Matrix.add_apply]
      exact (measurable_const.add hr.eval.eval).indicator hU
    · intro x _
      exact cutoff_ellipticMatrix nu hnu K (r x) (hrskew x).1 (hrskew x).2

/-- The L-infinity comparison for actual skew fields. The representative
changes used for the integrability arguments are confined to null sets. -/
theorem cutoff_Mu_sub_le_of_ae (nu : ℝ) (hnu : 0 < nu) (K : ℝ) (hK : 0 ≤ K) :
    ∃ L > (0 : ℝ), ∀ (U : Set (Vec d)) [IsFiniteMeasure (volumeMeasureOn U)],
      MeasurableSet U → (volume U).toReal ≠ 0 →
      ∀ (k₁ k₂ : CoeffField d) (_hk₁ : Measurable k₁) (_hk₂ : Measurable k₂) (ε : ℝ),
      0 ≤ ε →
      (∀ᵐ x ∂volumeMeasureOn U, matTranspose (k₁ x) = -k₁ x ∧
        matTranspose (k₂ x) = -k₂ x ∧ ‖k₁ x‖ ≤ K ∧ ‖k₂ x‖ ≤ K ∧
        ‖k₁ x - k₂ x‖ ≤ ε) →
      ∀ P : BlockVec d,
      |Mu U P (fun x => nu • (1 : Mat d) + k₁ x) -
        Mu U P (fun x => nu • (1 : Mat d) + k₂ x)| ≤ L * ε * blockVecDot P P := by
  let S : ℝ := (d : ℝ) ^ 2
  have hS : 0 ≤ S := sq_nonneg _
  obtain ⟨L, hL, hcomp⟩ := cutoff_Mu_sub_le (d := d) nu hnu (S * K) (mul_nonneg hS hK)
  refine ⟨L * (S + 1), mul_pos hL (by linarith), ?_⟩
  intro U inst hU hvol k₁ k₂ hk₁ hk₂ ε hε h P
  obtain ⟨r₁, hr₁, Lam₁, he₁⟩ := cutoff_coeff_elliptic_representative hU nu hnu K hK hk₁
    (h.mono fun _ hx => ⟨hx.1, hx.2.2.1⟩)
  obtain ⟨r₂, hr₂, Lam₂, he₂⟩ := cutoff_coeff_elliptic_representative hU nu hnu K hK hk₂
    (h.mono fun _ hx => ⟨hx.2.1, hx.2.2.2.1⟩)
  have hc₁ := Mu_congr_of_ae_eq (hr₁.mono fun _ hx => congrArg (fun c => nu • (1 : Mat d) + c) hx) P
  have hc₂ := Mu_congr_of_ae_eq (hr₂.mono fun _ hx => congrArg (fun c => nu • (1 : Mat d) + c) hx) P
  rw [hc₁, hc₂]
  have hAE : ∀ᵐ x ∂volumeMeasureOn U, matTranspose (r₁ x) = -r₁ x ∧
      matTranspose (r₂ x) = -r₂ x ∧ matrixOperatorNorm (r₁ x) ≤ S * K ∧
      matrixOperatorNorm (r₂ x) ≤ S * K ∧ matrixOperatorNorm (r₁ x - r₂ x) ≤ (S + 1) * ε := by
    filter_upwards [h, hr₁, hr₂] with x hx h1 h2
    rw [← h1, ← h2]
    exact ⟨hx.1, hx.2.1,
      (cutoff_operatorNorm_le_entrywise _).trans (mul_le_mul_of_nonneg_left hx.2.2.1 hS),
      (cutoff_operatorNorm_le_entrywise _).trans (mul_le_mul_of_nonneg_left hx.2.2.2.1 hS),
      (cutoff_operatorNorm_le_entrywise _).trans
        ((mul_le_mul_of_nonneg_left hx.2.2.2.2 hS).trans
          (mul_le_mul_of_nonneg_right (by linarith) hε))⟩
  simpa only [mul_assoc] using
    hcomp U hvol r₁ r₂ nu Lam₁ nu Lam₂ ((S + 1) * ε) he₁ he₂
      (mul_nonneg (by linarith) hε) hAE P

private theorem cutoff_Mu_continuousOn_skew (U V : Set (Vec d)) [IsFiniteMeasure (volumeMeasureOn V)]
    (hVU : V ⊆ U) (hV : MeasurableSet V) (hvol : (volume V).toReal ≠ 0)
    (nu : ℝ) (hnu : 0 < nu) (P : BlockVec d) :
    ContinuousOn (fun k : Lp (Mat d) ∞ (volumeMeasureOn U) =>
      Mu V P (fun x => nu • (1 : Mat d) + k x))
      {k | ∀ᵐ x ∂volumeMeasureOn U, matTranspose (k x) = -k x} := by
  intro κ hκ
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  let K := ‖κ‖ + 1
  obtain ⟨L, hL, hcomp⟩ := cutoff_Mu_sub_le_of_ae (d := d) nu hnu K (by dsimp [K]; positivity)
  let B := L * blockVecDot P P + 1
  have hP : 0 ≤ blockVecDot P P := add_nonneg (vecNormSq_nonneg _) (vecNormSq_nonneg _)
  have hB : 0 < B := by dsimp [B]; positivity
  refine ⟨min 1 (ε / B), lt_min one_pos (div_pos hε hB), ?_⟩
  intro kb hk hdist
  have hd : ‖kb - κ‖ < 1 := by
    rw [← dist_eq_norm]
    exact hdist.trans_le (min_le_left _ _)
  have hkB : ‖kb‖ ≤ K := by
    have h := norm_add_le (kb - κ) κ
    rw [sub_add_cancel] at h
    exact h.trans (by dsimp [K]; linarith)
  have hκB : ‖κ‖ ≤ K := by dsimp [K]; linarith
  have normAE (k : Lp (Mat d) ∞ (volumeMeasureOn U)) :
      ∀ᵐ x ∂volumeMeasureOn U, ‖k x‖ ≤ ‖k‖ := by
    simpa only [← toReal_eLpNorm, Lp.norm_def] using
      ae_le_lpNorm_exponent_top (Lp.memLp k)
  have hAE : ∀ᵐ x ∂volumeMeasureOn U, matTranspose (kb x) = -kb x ∧
      matTranspose (κ x) = -κ x ∧ ‖kb x‖ ≤ K ∧ ‖κ x‖ ≤ K ∧
      ‖kb x - κ x‖ ≤ ‖kb - κ‖ := by
    filter_upwards [hk, hκ, normAE kb, normAE κ, Lp.coeFn_sub kb κ, normAE (kb - κ)]
      with x hkb hκx hb hc he hdif
    refine ⟨hkb, hκx, hb.trans hkB, hc.trans hκB, ?_⟩
    change (kb - κ) x = kb x - κ x at he
    rw [← he]
    exact hdif
  have hmeas (k : Lp (Mat d) ∞ (volumeMeasureOn U)) : Measurable (fun x => k x) := by
    refine Measurable.of_eval fun i => Measurable.of_eval fun j => ?_
    have hcont : Continuous (fun A : Mat d => A i j) :=
      (continuous_apply j).comp (continuous_apply i)
    exact (hcont.comp_stronglyMeasurable (Lp.stronglyMeasurable k)).measurable
  have hAEV := hAE.filter_mono (ae_mono (Measure.restrict_mono hVU le_rfl))
  rw [Real.dist_eq]
  refine (hcomp V hV hvol kb κ (hmeas kb) (hmeas κ)
    ‖kb - κ‖ (norm_nonneg _) hAEV P).trans_lt ?_
  have hlt : ‖kb - κ‖ < ε / B := by
    rw [← dist_eq_norm]
    exact hdist.trans_le (min_le_right _ _)
  calc
    _ = (L * blockVecDot P P) * ‖kb - κ‖ := by ring
    _ ≤ B * ‖kb - κ‖ := mul_le_mul_of_nonneg_right (by dsimp [B]; linarith) (norm_nonneg _)
    _ < ε := by
      rw [mul_comm]
      exact (lt_div_iff₀ hB).1 hlt

/-- Continuity of the coarse doubled matrix on the a.e. skew subspace of
L-infinity. The domain can be any measurable set of positive finite volume. -/
theorem cutoff_coarseMatrix_continuousOn_skew_restrict (U V : Set (Vec d))
    [IsFiniteMeasure (volumeMeasureOn V)] (hVU : V ⊆ U) (hV : MeasurableSet V)
    (hvol : (volume V).toReal ≠ 0) (nu : ℝ) (hnu : 0 < nu) :
    ContinuousOn (fun k : Lp (Mat d) ∞ (volumeMeasureOn U) =>
      toFullBlockMat (coarseBlockMatrix V (fun x => nu • (1 : Mat d) + k x)))
      {k | ∀ᵐ x ∂volumeMeasureOn U, matTranspose (k x) = -k x} := by
  refine continuousOn_pi.2 fun α => continuousOn_pi.2 fun β => ?_
  have hentry (a : CoeffField d) :
      toFullBlockMat (coarseBlockMatrix V a) α β = coarseBlockEntry V a α β := by
    cases α <;> cases β <;> rfl
  simp only [hentry]
  by_cases hab : α = β
  · simp only [coarseBlockEntry, dite_eq_left hab]
    exact continuousOn_const.mul (cutoff_Mu_continuousOn_skew U V hVU hV hvol nu hnu _)
  · simp only [coarseBlockEntry, dite_eq_right hab]
    exact ((cutoff_Mu_continuousOn_skew U V hVU hV hvol nu hnu _).sub
      (cutoff_Mu_continuousOn_skew U V hVU hV hvol nu hnu _)).sub
        (cutoff_Mu_continuousOn_skew U V hVU hV hvol nu hnu _)

/-- Continuity on one domain equipped with the L-infinity topology. -/
theorem cutoff_coarseMatrix_continuousOn_skew (U : Set (Vec d))
    [IsFiniteMeasure (volumeMeasureOn U)] (hU : MeasurableSet U)
    (hvol : (volume U).toReal ≠ 0) (nu : ℝ) (hnu : 0 < nu) :
    ContinuousOn (fun k : Lp (Mat d) ∞ (volumeMeasureOn U) =>
      toFullBlockMat (coarseBlockMatrix U (fun x => nu • (1 : Mat d) + k x)))
      {k | ∀ᵐ x ∂volumeMeasureOn U, matTranspose (k x) = -k x} :=
  cutoff_coarseMatrix_continuousOn_skew_restrict U U Set.Subset.rfl hU hvol nu hnu

end SpontaneousStochasticity.CoarseObservables
