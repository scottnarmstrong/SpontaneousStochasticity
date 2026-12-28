module

public import SpontaneousStochasticity.Interfaces.Dirmean
public import SpontaneousStochasticity.Pairing.RandomScore
import Algsuperdiff.StochasticProcess.Common.Regularity.Freezing.BoundaryFreezingRadius
import Algsuperdiff.StochasticProcess.Common.DivergenceForm.Decay.LocalizedSkewAlgebra
import SpontaneousStochasticity.Classical.CubeGeometry
import SpontaneousStochasticity.LocalBlock.DirichletStability
import SpontaneousStochasticity.LocalBlock.GradientFlux

/-! # The affine-trace gradient as an L² class on the raw coefficient carrier -/

public section

namespace SpontaneousStochasticity.LocalBlock

open MeasureTheory Homogenization
open Homogenization.Book.Ch02
open Algsuperdiff.Section4.Support
open Algsuperdiff.StochasticProcess.Common.Regularity.Freezing
open DivergenceFormProcess.Form ZeroTraceSobolev Pairing
open scoped Matrix.Norms.L2Operator

private theorem localBlock_extension_skew {d : ℕ} {W : Set (Vec d)}
    (k : PairingSkewField W) (x : Vec d) : matTranspose (pairingSkewExtension k x) =
      -pairingSkewExtension k x := by
  by_cases hx : x ∈ closure W
  · simpa only [pairingSkewExtension, dite_eq_left hx] using k.2 ⟨x, hx⟩
  · simp only [pairingSkewExtension, dite_eq_right hx, matTranspose, Matrix.transpose_zero, neg_zero]

private theorem localBlock_extension_continuousOn {d : ℕ} {W : Set (Vec d)}
    (k : PairingSkewField W) : ContinuousOn (pairingSkewExtension k) (closure W) := by
  rw [continuousOn_iff_continuous_domRestrict]
  have he : (closure W).domRestrict (pairingSkewExtension k) = k.1 := by
    funext x
    simp only [Set.domRestrict, pairingSkewExtension, dite_eq_left x.2]
  rw [he]
  exact k.1.continuous

private theorem localBlock_applyMat_norm_le {d : ℕ} {W : Set (Vec d)}
    [CompactSpace (closure W)] (k : PairingSkewField W) {x : Vec d} (hx : x ∈ closure W) :
    ‖HilbertVec.applyMat (pairingSkewExtension k x)‖ ≤ ‖k.1‖ := by
  rw [show ‖HilbertVec.applyMat (pairingSkewExtension k x)‖ =
      matrixOperatorNorm (pairingSkewExtension k x) by rw [matrixOperatorNorm]; congr 1]
  rw [matrixOperatorNorm_eq_l2_opNorm, pairingSkewExtension, dite_eq_left hx]
  exact ContinuousMap.norm_coe_le_norm (f := k.1) ⟨x, hx⟩

private theorem localBlock_skewElliptic {d : ℕ} {W : Set (Vec d)}
    [CompactSpace (closure W)] (hW : MeasurableSet W)
    (ν : {v : ℝ // 0 < v}) (k : PairingSkewField W) :
    IsEllipticFieldOn ν.1 ((ν.1 ^ 2 + ‖k.1‖ ^ 2) / ν.1) W
      (fun x => ν.1 • (1 : Mat d) + pairingSkewExtension k x) := by
  have he (x : Vec d) : ν.1 • (1 : Mat d) + pairingSkewExtension k x -
      ν.1 • (1 : Mat d) = pairingSkewExtension k x := add_sub_cancel_left _ _
  apply isEllipticFieldOn_of_symmPart_eq_of_continuousOn hW subset_closure ν.2
  · exact fun x => DivergenceFormProcess.Decay.symmPart_scalar_add_skew rfl
      (localBlock_extension_skew k x)
  · simpa only [he] using localBlock_extension_continuousOn k
  · simpa only [he] using fun x hx => localBlock_applyMat_norm_le k hx

/-- The gradient class of the existing affine-trace Dirichlet value,
computed by the same zero-discount variational solution. -/
noncomputable def localBlock_affineGradient {d : ℕ} [NeZero d] (z : Vec d) (r : ℝ)
    (ν : {v : ℝ // 0 < v}) (k : PairingSkewField (openCube z r))
    (e : Vec d) (hr : 0 < r) : HilbertVectorL2 (openCube z r) :=
  let Q := openCube z r
  letI : CompactSpace (closure Q) := isCompact_iff_compactSpace.1
    (by rw [Classical.closure_openCube_eq_supClosedBall z hr]; exact isCompact_closedBall _ _)
  let hQ := Resolvent.killed_openCube_domain z r
  let A := fun x => ν.1 • (1 : Mat d) + pairingSkewExtension k x
  let hA := localBlock_skewElliptic hQ.isOpen.measurableSet ν k
  letI : IsFiniteMeasure (volumeMeasureOn Q) := hQ.isFiniteMeasure_restrict_volume
  let a := H1Function.affineOnIsSobolevRegularDomain hQ.isSobolevRegularDomain e
  a.gradToHilbertVectorL2 +
    gradient (Resolvent.killedLoadSolution hQ ν.2 (le_refl 0) hA
      (0, toHilbertVectorL2OfVecField (memVectorL2_matVecMul_of_isEllipticFieldOn
        (a := A) hA a.grad_memVectorL2)))

/-- The gradient class and the existing affine Dirichlet value have a
common H¹ representative satisfying the exact affine trace and equation. -/
theorem localBlock_affineGradient_has_lift {d : ℕ} [NeZero d] (z : Vec d) (r : ℝ)
    (ν : {v : ℝ // 0 < v}) (k : PairingSkewField (openCube z r))
    (e : Vec d) (hr : 0 < r) :
    let Q := openCube z r
    let A := fun x => ν.1 • (1 : Mat d) + pairingSkewExtension k x
    ∃ u : H1Function Q,
      Interfaces.Dirmean.isDirichletCellPotential Q A e u ∧
        u.gradToHilbertVectorL2 = localBlock_affineGradient z r ν k e hr := by
  intro Q A
  let hQ := Resolvent.killed_openCube_domain z r
  let : CompactSpace (closure Q) := isCompact_iff_compactSpace.1
    (by rw [Classical.closure_openCube_eq_supClosedBall z hr]; exact isCompact_closedBall _ _)
  let hA := localBlock_skewElliptic hQ.isOpen.measurableSet ν k
  let : IsFiniteMeasure (volumeMeasureOn Q) := hQ.isFiniteMeasure_restrict_volume
  let a := H1Function.affineOnIsSobolevRegularDomain hQ.isSobolevRegularDomain e
  obtain ⟨w, hw, htrace, he⟩ := Affine.exists_affine_dirichlet_lift ν.2 hA e
  refine ⟨a + w.toH1Function, ⟨⟨a, ?_, ?_, htrace⟩, he⟩, ?_⟩
  · exact H1Function.affineOnIsSobolevRegularDomain_apply hQ.isSobolevRegularDomain e
  · exact H1Function.affineOnIsSobolevRegularDomain_grad hQ.isSobolevRegularDomain e
  · rw [H1Function.gradToHilbertVectorL2_add]
    change a.gradToHilbertVectorL2 + w.toH1Function.gradToHilbertVectorL2 =
      a.gradToHilbertVectorL2 + gradient (Resolvent.killedLoadSolution hQ ν.2 (le_refl 0) hA
        (0, toHilbertVectorL2OfVecField (memVectorL2_matVecMul_of_isEllipticFieldOn hA
          a.grad_memVectorL2)))
    exact congrArg (a.gradToHilbertVectorL2 + ·)
      ((gradient_ofH10Function w).symm.trans (congrArg (fun u => gradient u) hw))

private theorem localBlock_extension_sub_opNorm_le {d : ℕ} {W : Set (Vec d)}
    [CompactSpace (closure W)] (k l : PairingSkewField W) {x : Vec d} (hx : x ∈ W) :
    matrixOperatorNorm (pairingSkewExtension k x - pairingSkewExtension l x) ≤
      ‖k.1 - l.1‖ := by
  let y : closure W := ⟨x, subset_closure hx⟩
  rw [matrixOperatorNorm_eq_l2_opNorm, pairingSkewExtension, pairingSkewExtension,
    dite_eq_left y.2, dite_eq_left y.2]
  exact ContinuousMap.norm_coe_le_norm (k.1 - l.1) y

/-- Continuity of the affine-trace gradient on the unrestricted compact
coefficient carrier. The coercivity constant is the same at every
sample, because the variable part is skew. -/
theorem localBlock_affineGradient_continuous {d : ℕ} [NeZero d] (z : Vec d) (r : ℝ)
    (ν : {v : ℝ // 0 < v}) (e : Vec d) (hr : 0 < r) :
    Continuous (fun k : PairingSkewField (openCube z r) =>
      localBlock_affineGradient z r ν k e hr) := by
  let Q := openCube z r
  let hQ := Resolvent.killed_openCube_domain z r
  let : CompactSpace (closure Q) := isCompact_iff_compactSpace.1
    (by rw [Classical.closure_openCube_eq_supClosedBall z hr]; exact isCompact_closedBall _ _)
  let A (k : PairingSkewField Q) := fun x => ν.1 • (1 : Mat d) + pairingSkewExtension k x
  let g (k : PairingSkewField Q) := localBlock_affineGradient z r ν k e hr
  have hstab (k l : PairingSkewField Q) :
      ν.1 * ‖g k - g l‖ ≤ ‖k.1 - l.1‖ * ‖g l‖ := by
    obtain ⟨u, ⟨⟨a, ha, hag, ht⟩, hu⟩, hgu⟩ :=
      localBlock_affineGradient_has_lift z r ν k e hr
    obtain ⟨v, ⟨⟨b, hb, hbg, ht'⟩, hv⟩, hgv⟩ :=
      localBlock_affineGradient_has_lift z r ν l e hr
    have hab : a = b := H1Function.ext
      (funext fun x => (ha x).trans (hb x).symm)
      (funext fun x => (hag x).trans (hbg x).symm)
    have hAk := localBlock_skewElliptic hQ.isOpen.measurableSet ν k
    have hAl := localBlock_skewElliptic hQ.isOpen.measurableSet ν l
    have hs := localBlock_dirichletGradient_stability ν.2 (pairingSkewExtension k)
      (Filter.Eventually.of_forall (localBlock_extension_skew k)) (A l)
      u v a ht (hab.symm ▸ ht') hAk hAl hu hv
    let F (x : Vec d) := matVecMul (A l x) (v.grad x) - matVecMul (A k x) (v.grad x)
    have hf : MemVectorL2 Q F :=
      (memVectorL2_matVecMul_of_isEllipticFieldOn hAl v.grad_memVectorL2).sub
        (memVectorL2_matVecMul_of_isEllipticFieldOn hAk v.grad_memVectorL2)
    let D (x : Vec d) := pairingSkewExtension l x - pairingSkewExtension k x
    have he : F = fun x => matVecMul (D x) (v.grad x) := by
      funext x
      dsimp only [F, D, A]
      rw [← sub_matVecMul]
      congr 1
      abel
    have hD : ∀ᵐ x ∂volume.restrict Q, matrixOperatorNorm (D x) ≤ ‖k.1 - l.1‖ := by
      filter_upwards [ae_restrict_mem hQ.isOpen.measurableSet] with x hx
      rw [norm_sub_rev]
      exact localBlock_extension_sub_opNorm_le l k hx
    have hbd : ‖toHilbertVectorL2OfVecField hf‖ ≤
        ‖k.1 - l.1‖ * ‖v.gradToHilbertVectorL2‖ := by
      change ‖toHilbertVectorL2OfVecField hf‖ ≤
        ‖k.1 - l.1‖ * ‖toHilbertVectorL2OfVecField v.grad_memVectorL2‖
      revert hf
      rw [he]
      intro hf
      exact localBlock_gradientFlux_l2_le v.grad_memVectorL2 hf (norm_nonneg _) hD
    dsimp only [g]
    rw [← hgu, ← hgv]
    exact hs.trans hbd
  change Continuous g
  apply continuous_iff_continuousAt.2
  intro l
  apply Metric.continuousAt_iff.2
  intro ε hε
  let δ := ε * ν.1 / (‖g l‖ + 1)
  have hδ : 0 < δ := div_pos (mul_pos hε ν.2) (by positivity)
  refine ⟨δ, hδ, fun k hk => ?_⟩
  have hkl : ‖k.1 - l.1‖ < δ := by simpa only [Subtype.dist_eq, dist_eq_norm] using hk
  have hs := hstab k l
  have hmul : ‖k.1 - l.1‖ * ‖g l‖ < ε * ν.1 := by
    calc
      _ ≤ ‖k.1 - l.1‖ * (‖g l‖ + 1) := by gcongr; linarith
      _ < δ * (‖g l‖ + 1) := mul_lt_mul_of_pos_right hkl (by positivity)
      _ = _ := div_mul_cancel₀ _ (by positivity : 0 < ‖g l‖ + 1).ne'
  rw [dist_eq_norm]
  exact lt_of_mul_lt_mul_left (hs.trans_lt (by simpa only [mul_comm ε] using hmul)) ν.2.le

end SpontaneousStochasticity.LocalBlock
