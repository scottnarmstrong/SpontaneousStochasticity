module

public import SpontaneousStochasticity.UniformRates.Interfaces.Continuity
public import Homogenization.Sobolev.H1.Algebra.H10Function
import Algsuperdiff.StochasticProcess.Common.Regularity.Freezing.LocalContrast
import Homogenization.CoarseGraining.ThetaEllipticity
import Homogenization.Sobolev.PotentialSolenoidalL2
import Mathlib.MeasureTheory.Function.Holder

/-! # The divergence-free flux of the normalized Dirichlet equation -/

public section

namespace SpontaneousStochasticity.UniformRates.LevelEnergy

open DivergenceFormProcess.Form ZeroTraceSobolev Homogenization MeasureTheory Resolvent
open Algsuperdiff.StochasticProcess.Common.Regularity.Freezing
open scoped ENNReal Matrix.Norms.Elementwise

variable {d : ℕ} {Q : Set (Vec d)} {A K : ℝ}

/-- The total flux includes the divergence datum with a plus sign. The
two pointwise bounds record growth and coercivity in Euclidean norm. -/
structure HasFlux (u : H10Function Q) (F : Vec d → Vec d) (K A : ℝ) : Prop where
  mem : MemVectorL2 Q F
  test : ∀ v : H10Function Q, (∫ y in Q, vecDot (F y) (v.toH1Function.grad y)) = 0
  bounds : ∀ᵐ y ∂volume.restrict Q,
    let p := u.toH1Function.grad y
    ‖HilbertVec.ofVec (F y)‖ ≤ K * ‖HilbertVec.ofVec p‖ + A ∧
    ‖HilbertVec.ofVec p‖ ^ 2 ≤ vecDot (F y) p + A * ‖HilbertVec.ofVec p‖

theorem norm_neg_vec (p : Vec d) : ‖HilbertVec.ofVec (-p)‖ = ‖HilbertVec.ofVec p‖ := by
  change ‖(HilbertVec.ofVecL d) (-p)‖ = ‖(HilbertVec.ofVecL d) p‖
  rw [map_neg, norm_neg]

theorem HasFlux.neg {u : H10Function Q} {F : Vec d → Vec d} (h : HasFlux u F K A) :
    HasFlux (-u) (-F) K A := by
  refine ⟨h.mem.neg, ?_, ?_⟩
  · intro v
    simp only [Pi.neg_apply, vecDot_neg_left, integral_neg, h.test, neg_zero]
  · filter_upwards [h.bounds] with y hy
    change ‖HilbertVec.ofVec (-F y)‖ ≤ K * ‖HilbertVec.ofVec ((-u.toH1Function).grad y)‖ + A ∧
      ‖HilbertVec.ofVec ((-u.toH1Function).grad y)‖ ^ 2 ≤
        vecDot (-F y) ((-u.toH1Function).grad y) + A * ‖HilbertVec.ofVec ((-u.toH1Function).grad y)‖
    simp only [H1Function.neg_grad, norm_neg_vec, vecDot_neg_left, vecDot_neg_right, neg_neg]
    exact hy

private theorem mem_flux {a : CoeffField d} (ha : MemLp a ∞ (volume.restrict Q))
    (u : H1Function Q) : MemVectorL2 Q (fun y => matVecMul (a y) (u.grad y)) := by
  let ev : (HilbertVec d →L[ℝ] HilbertVec d) →L[ℝ] HilbertVec d →L[ℝ] HilbertVec d :=
    (ContinuousLinearMap.apply ℝ (HilbertVec d)).flip
  have hm : MemLp (fun y => HilbertVec.applyMat (a y)) ∞ (volume.restrict Q) :=
    matrixToHilbertOperator.comp_memLp' ha
  have hu := memHilbertVectorL2_hilbertifyVecField u.grad_memVectorL2
  have h := (HilbertVec.continuousLinearEquivVec d).toContinuousLinearMap.comp_memLp'
    (ev.memLp_of_bilin 2 hm hu)
  simpa only [Function.comp_def, ContinuousLinearEquiv.coe_coe,
    HilbertVec.continuousLinearEquivVec_apply, ev, ContinuousLinearMap.flip_apply,
    ContinuousLinearMap.apply_apply, HilbertVec.applyMat_apply, hilbertifyVecField,
    HilbertVec.toVec_ofVec] using h

private theorem weak_flux {u : H10Function Q} {k : CoeffField d} {G : HilbertVectorL2 Q}
    (hu : solvesDirichlet 1 k 0 G (ofH10Function u)) (v : H10Function Q) :
    (∫ y in Q, vecDot (matVecMul (1 + k y) (u.toH1Function.grad y)) (v.toH1Function.grad y)) =
      -(∫ y in Q, vecDot (G y).toVec (v.toH1Function.grad y)) := by
  have h := hu (ofH10Function v)
  rw [killed_coefficientPairing_lifts, inner_zero_left, zero_sub,
    gradient_ofH10Function, L2.inner_def] at h
  simp only [one_smul] at h
  rw [h]
  congr 1
  apply integral_congr_ae
  filter_upwards [v.toH1Function.coeFn_gradToHilbertVectorL2] with y hy
  rw [hy, HilbertVec.inner_def]
  rfl

private theorem flux_bounds {k : Mat d} (hs : matTranspose k = -k)
    (hk : ‖HilbertVec.applyMat (1 + k)‖ ≤ K)
    (p : Vec d) {g : HilbertVec d} (hg : ‖g‖ ≤ A) :
    let F := matVecMul (1 + k) p + g.toVec
    ‖HilbertVec.ofVec F‖ ≤ K * ‖HilbertVec.ofVec p‖ + A ∧
    ‖HilbertVec.ofVec p‖ ^ 2 ≤ vecDot F p + A * ‖HilbertVec.ofVec p‖ := by
  have hskew : vecDot (matVecMul k p) p = 0 := by
    have h : vecDot (matVecMul k p) p = -vecDot (matVecMul k p) p := by
      conv_lhs => rw [← vecDot_matVecMul_transpose, hs, neg_matVecMul, vecDot_neg_right, vecDot_comm p]
    linarith
  constructor
  · have h := (HilbertVec.applyMat (1 + k)).le_of_opNorm_le hk (HilbertVec.ofVec p)
    rw [HilbertVec.applyMat_apply, HilbertVec.toVec_ofVec] at h
    change ‖HilbertVec.ofVecL d (_ + g.toVec)‖ ≤ _
    rw [map_add, HilbertVec.ofVecL_apply, HilbertVec.ofVecL_apply, HilbertVec.ofVec_toVec]
    exact (norm_add_le _ _).trans (add_le_add h hg)
  · have h := (abs_real_inner_le_norm g (HilbertVec.ofVec p)).trans
      (mul_le_mul_of_nonneg_right hg (norm_nonneg _))
    rw [HilbertVec.inner_def, HilbertVec.toVec_ofVec] at h
    rw [vecDot_add_left, add_matVecMul, matVecMul_one, vecDot_add_left, hskew,
      HilbertVec.norm_sq_ofVec]
    linarith only [(abs_le.mp h).1]

/-- A common growth constant for all essentially bounded skew fields.
It depends only on the dimension and the entrywise bound. -/
theorem exists_growth (d : ℕ) (B : ℝ) (hB : 0 ≤ B) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ k : Mat d, ‖k‖ ≤ B → ‖HilbertVec.applyMat (1 + k)‖ ≤ K := by
  let T : (Fin d → Fin d → ℝ) →L[ℝ] HilbertVec d →L[ℝ] HilbertVec d := matrixToHilbertOperator
  refine ⟨‖T‖ * (‖(1 : Mat d)‖ + B), by positivity, ?_⟩
  intro k hk
  exact (T.le_opNorm ((1 : Mat d) + k)).trans (mul_le_mul_of_nonneg_left
    ((norm_add_le _ _).trans (add_le_add le_rfl hk)) (norm_nonneg _))

/-- The weak equation gives an integrable pairing with every zero-trace
test, with coefficient and load combined into a single flux. -/
theorem exists_flux {u : H10Function Q} {k : CoeffField d} {G : HilbertVectorL2 Q}
    (hu : solvesDirichlet 1 k 0 G (ofH10Function u))
    (hk : MemLp k ∞ (volume.restrict Q))
    (hs : ∀ᵐ y ∂volume.restrict Q, matTranspose (k y) = -k y ∧
      ‖HilbertVec.applyMat (1 + k y)‖ ≤ K)
    (hg : ∀ᵐ y ∂volume.restrict Q, ‖G y‖ ≤ A) :
    ∃ F, HasFlux u F K A := by
  have hm : MemLp (fun y => (1 : Mat d) + k y) ∞ (volume.restrict Q) :=
    (memLp_top_const (1 : Mat d)).add hk
  have hp := mem_flux hm u.toH1Function
  have hG : MemVectorL2 Q (fun y => (G y).toVec) :=
    (HilbertVec.continuousLinearEquivVec d).toContinuousLinearMap.comp_memLp' (Lp.memLp G)
  refine ⟨fun y => matVecMul (1 + k y) (u.toH1Function.grad y) + (G y).toVec,
    hp.add hG, ?_, ?_⟩
  · intro v
    simp only [vecDot_add_left]
    rw [integral_add (integrableOn_vecDot_of_memVectorL2 hp v.toH1Function.grad_memVectorL2)
      (integrableOn_vecDot_of_memVectorL2 hG v.toH1Function.grad_memVectorL2),
      weak_flux hu v, neg_add_cancel]
  · filter_upwards [hs, hg] with y hy hyG
    exact flux_bounds hy.1 hy.2 _ hyG

end SpontaneousStochasticity.UniformRates.LevelEnergy
