module

public import SpontaneousStochasticity.CoarseObservables.MatrixContinuity
public import Homogenization.Book.Ch03.ABK26.LocalCoarseGrainingResponse
import Homogenization.Book.Ch02.Theorems.DeterministicIdentities
import Homogenization.CoarseGraining.CoarseBounds.AeBridge

/-! # The compatible cube coefficient family on an L-infinity ball -/

public section

namespace SpontaneousStochasticity.CoarseObservables

open Homogenization MeasureTheory
open Homogenization.Book.Ch02 (CoeffOn cubeDomain TriadicCoeffFamily)
open scoped ENNReal Matrix.Norms.Elementwise

variable {d : ℕ}

/-- An L-infinity ball in the a.e. skew subspace on the open parent cube. -/
abbrev CutoffSkewBall (Q : TriadicCube d) (K : ℝ) :=
  {k : Lp (Mat d) ∞ (volumeMeasureOn (openCubeSet Q)) //
    ‖k‖ ≤ K ∧ ∀ᵐ x ∂volumeMeasureOn (openCubeSet Q), matTranspose (k x) = -k x}

private theorem cutoff_coeff_ae_bound (Q : TriadicCube d) (K : ℝ) (k : CutoffSkewBall Q K) :
    ∀ᵐ x ∂volumeMeasureOn (openCubeSet Q), ‖k.1 x‖ ≤ K := by
  have hn := ae_le_lpNorm_exponent_top (Lp.memLp k.1)
  have he : lpNorm (fun x => k.1 x) ∞ (volumeMeasureOn (openCubeSet Q)) = ‖k.1‖ := by
    rw [← toReal_eLpNorm, Lp.norm_def]
  exact hn.mono fun _ hx => (hx.trans_eq he).trans k.2.1

/-- The a.e. coefficient on the parent cube, with one microscopic ellipticity
bound for the entire L-infinity ball. -/
@[expose] noncomputable def cutoffLinfCoeffOn (Q : TriadicCube d)
    (nu : {r : ℝ // 0 < r}) (K : ℝ) (k : CutoffSkewBall Q K) :
    CoeffOn (cubeDomain Q) where
  toCoeffField := fun x => (nu : ℝ) • (1 : Mat d) + k.1 x
  lam := nu
  Lam := ((d : ℝ) * (d : ℝ) * ((nu : ℝ) + K) ^ 2 + (nu : ℝ) ^ 2) / nu
  lam_pos := nu.2
  lam_le_Lam := by
    apply (le_div_iff₀ nu.2).2
    have hh := mul_nonneg (mul_nonneg (Nat.cast_nonneg (α := ℝ) d) (Nat.cast_nonneg d))
      (sq_nonneg ((nu : ℝ) + K))
    nlinarith only [hh]
  aeStronglyMeasurable := by
    intro i j
    have he : Continuous (fun A : Mat d => A i j) :=
      (continuous_apply j).comp (continuous_apply i)
    have h := (he.comp_stronglyMeasurable (Lp.stronglyMeasurable k.1)).measurable
    have h' : Measurable (fun x => ((nu : ℝ) • (1 : Mat d) + k.1 x) i j) := by
      simp only [Matrix.add_apply]
      exact measurable_const.add h
    classical
    rw [show (fun x => restrictCoeffField (cubeDomain Q : Set (Vec d))
          (fun x => (nu : ℝ) • (1 : Mat d) + k.1 x) x i j) =
        (openCubeSet Q).indicator (fun x => ((nu : ℝ) • (1 : Mat d) + k.1 x) i j) by
      funext x
      let A : CoeffField d := fun y => (nu : ℝ) • (1 : Mat d) + k.1 y
      change restrictCoeffField (cubeDomain Q : Set (Vec d)) A x i j =
        (openCubeSet Q).indicator (fun y => A y i j) x
      by_cases hx : x ∈ openCubeSet Q
      · have hx' : x ∈ (cubeDomain Q : Set (Vec d)) := hx
        have hmat : restrictCoeffField (cubeDomain Q : Set (Vec d)) A x = A x := by
          unfold restrictCoeffField
          rw [ite_eq_left hx']
        rw [hmat, Set.indicator_of_mem hx]
      · have hx' : x ∉ (cubeDomain Q : Set (Vec d)) := hx
        have hmat : restrictCoeffField (cubeDomain Q : Set (Vec d)) A x = 0 := by
          unfold restrictCoeffField
          rw [ite_eq_right hx']
        rw [hmat, Set.indicator_of_notMem hx, Matrix.zero_apply]]
    exact (h'.indicator (measurableSet_openCubeSet Q)).aestronglyMeasurable
  aeElliptic := by
    filter_upwards [k.2.2, cutoff_coeff_ae_bound Q K k] with x hx hK
    exact cutoff_ellipticMatrix nu nu.2 K (k.1 x) hx hK

/-- The same coefficient on all descendants of the parent. -/
@[expose] noncomputable def cutoffLinfTriadicFamily [NeZero d] (Q : TriadicCube d)
    (nu : {r : ℝ // 0 < r}) (K : ℝ) (k : CutoffSkewBall Q K) : TriadicCoeffFamily d :=
  Book.Ch03.ABK26.rootPointwiseCoeffFamily Q (cutoffLinfCoeffOn Q nu K k)

private theorem cutoff_book_coarseMatrix_eq (U : Book.Ch02.Domain d) (a : CoeffOn U) :
    Book.Ch02.coarseBlockMatrix U a = coarseBlockMatrix (U : Set (Vec d)) a.toCoeffField := by
  apply eq_coarseBlockMatrix_of_isCoarseBlockMatrix
  refine ⟨Book.Ch02.isSymmetricBlockMat_coarseBlockMatrix U a, fun P => ?_⟩
  rw [← Book.Ch02.doubledMu_eq_Mu]
  exact (Book.Ch02.doubledMuTheory U a).mu_quadratic P

theorem cutoffLinfTriadicFamily_ae_eq_on_descendant [NeZero d]
    (Q R : TriadicCube d) (hR : openCubeSet R ⊆ openCubeSet Q)
    (nu : {r : ℝ // 0 < r}) (K : ℝ) (k : CutoffSkewBall Q K) :
    ((cutoffLinfTriadicFamily Q nu K k).coeffOn R).toCoeffField
        =ᵐ[volumeMeasureOn (openCubeSet R)] (fun x => (nu : ℝ) • (1 : Mat d) + k.1 x) :=
  (Internal.Ch02.BookCh02.pointwiseCoeffField_ae_eq (cubeDomain Q) (cutoffLinfCoeffOn Q nu K k)
    ).filter_mono (ae_mono (Measure.restrict_mono hR le_rfl))

/-- The per-cube coarse matrix of the compatible family varies continuously
in the parent cube's L-infinity topology. -/
theorem continuous_cutoffLinfTriadicFamily_matrix [NeZero d] (Q R : TriadicCube d)
    (hR : openCubeSet R ⊆ openCubeSet Q) (nu : {r : ℝ // 0 < r}) (K : ℝ) :
    Continuous (fun k : CutoffSkewBall Q K =>
      toFullBlockMat (Book.Ch02.coarseBlockMatrix (cubeDomain R)
        ((cutoffLinfTriadicFamily Q nu K k).coeffOn R))) := by
  let : IsFiniteMeasure (volumeMeasureOn (openCubeSet R)) :=
    (isBoundedDomain_openCubeSet R).isFiniteMeasure_restrict_volume
  have hvol : (volume (openCubeSet R)).toReal ≠ 0 := by
    rw [volume_openCubeSet_toReal]
    exact (cubeVolume_pos R).ne'
  have h := cutoff_coarseMatrix_continuousOn_skew_restrict (openCubeSet Q) (openCubeSet R)
    hR (measurableSet_openCubeSet R) hvol nu.1 nu.2
  refine (h.comp_continuous continuous_subtype_val (fun k => k.2.2)).congr ?_
  intro k
  rw [cutoff_book_coarseMatrix_eq, Homogenization.Book.Ch02.cubeDomain_coe,
    coarseBlockMatrix_congr_of_ae_eq (cutoffLinfTriadicFamily_ae_eq_on_descendant Q R hR nu K k)]
  rfl

end SpontaneousStochasticity.CoarseObservables
