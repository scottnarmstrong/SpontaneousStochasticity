module

public import SpontaneousStochasticity.Resolvent.Energy
public import SpontaneousStochasticity.Statements.Defs.OpenCube
public import Algsuperdiff.StochasticProcess.Common.Regularity.Ported.ZerothOrderCarrier
import Algsuperdiff.StochasticProcess.Common.DivergenceForm.WholeSpace.ExitMeanValueIdentificationCarrier
import Homogenization.CoarseGraining.ThetaEllipticity
import Homogenization.HighContrast.Coupled.Stampacchia.LevelEnergy
import Homogenization.Sobolev.Foundations.AxisCube
import Homogenization.Sobolev.MatchedPair.Core
import Homogenization.Sobolev.PotentialSolenoidalL2
import Mathlib.MeasureTheory.Function.Holder

/-!
# Comparison for square-integrable scalar and divergence loads

The estimates use the Euclidean gradient norm, and coefficient bounds use
the operator norm on the same Euclidean space.
-/

public section

namespace SpontaneousStochasticity.Resolvent

open DivergenceFormProcess.Form Homogenization MeasureTheory
open Algsuperdiff.StochasticProcess.Common.Regularity.Ported
open scoped ENNReal RealInnerProductSpace

variable {d : ℕ} {Q : Set (Vec d)}

private theorem openCube_isOpenBoundedConvexDomain (z : Vec d) (r : ℝ) :
    IsOpenBoundedConvexDomain (openCube z r) := by
  have heq : openCube z r = axisCube (fun i => z i - r / 2) r := by
    unfold openCube axisCube
    congr 1
    funext i
    congr 1
    ring
  rw [heq]
  exact isOpenBoundedConvexDomain_axisCube _ _

private theorem vector_pairing (G : HilbertVectorL2 Q) (v : H1Function Q) :
    (∫ x in Q, vecDot (G x).toVec (v.grad x)) = inner ℝ G v.gradToHilbertVectorL2 := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [v.coeFn_gradToHilbertVectorL2] with x hx
  change vecDot (G x).toVec (v.grad x) = inner ℝ (G x) (v.gradToHilbertVectorL2 x)
  rw [hx, HilbertVec.inner_def]
  rfl

private theorem shifted_two_load_test {a : CoeffField d} {lam : ℝ}
    (F : ScalarL2 Q) (G : HilbertVectorL2 Q) {u : H1Function Q}
    (hu : IsMatrixDivFormWeakSolutionZerothOrderOn a Q u
      (fun x => F x - lam * u.toFun x) (fun x => (G x).toVec)) (v : H10Function Q) :
    lam * inner ℝ u.toScalarL2 v.toH1Function.toScalarL2 +
        (∫ x in Q, vecDot (matVecMul (a x) (u.grad x)) (v.toH1Function.grad x)) =
      inner ℝ F v.toH1Function.toScalarL2 - inner ℝ G v.toH1Function.gradToHilbertVectorL2 := by
  let w := v.toH1Function
  have huv :
      (∫ x in Q, u.toFun x * w.toFun x) = inner ℝ u.toScalarL2 w.toScalarL2 := by
    rw [← killedWeak_scalar_pairing]
    apply integral_congr_ae
    filter_upwards [u.coeFn_toScalarL2] with x hx
    exact congrArg (fun t => t * w.toFun x) hx.symm
  have hg : Integrable (fun x => lam * (u.toFun x * w.toFun x)) (volume.restrict Q) :=
    (u.memL2.integrable_mul w.memL2).const_mul lam
  have hf : Integrable (fun x => F x * w.toFun x) (volume.restrict Q) :=
    (Lp.memLp F).integrable_mul w.memL2
  have h := hu v
  change (∫ x in Q, vecDot (matVecMul (a x) (u.grad x)) (w.grad x)) =
    (∫ x in Q, (F x - lam * u.toFun x) * w.toFun x) -
      ∫ x in Q, vecDot (G x).toVec (w.grad x) at h
  simp only [sub_mul, mul_assoc] at h
  rw [integral_sub hf hg, integral_const_mul, huv, killedWeak_scalar_pairing,
    vector_pairing] at h
  linarith only [h]

private theorem applyMat_add (A B : Mat d) :
    HilbertVec.applyMat (A + B) = HilbertVec.applyMat A + HilbertVec.applyMat B := by
  apply ContinuousLinearMap.ext
  intro x
  simp only [HilbertVec.applyMat_apply, add_matVecMul, add_apply]
  exact map_add (HilbertVec.continuousLinearEquivVec d).symm _ _

private theorem applyMat_sub (A B : Mat d) :
    HilbertVec.applyMat (A - B) = HilbertVec.applyMat A - HilbertVec.applyMat B := by
  apply ContinuousLinearMap.ext
  intro x
  simp only [HilbertVec.applyMat_apply, sub_matVecMul, sub_apply]
  exact map_sub (HilbertVec.continuousLinearEquivVec d).symm _ _

private theorem memLp_add_constant {α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E]
    {μ : Measure α} {f : α → E} (A : E) (hf : MemLp f ∞ μ) :
    MemLp (fun x => A + f x) ∞ μ := by
  change MemLp ((fun _ : α => A) + f) ∞ μ
  exact (memLp_top_const A).add hf

private theorem memLp_viscous_operator (nu : ℝ) {k : CoeffField d}
    (hk : MemLp (fun x => HilbertVec.applyMat (k x)) ∞ (volume.restrict Q)) :
    MemLp (fun x => HilbertVec.applyMat (nu • (1 : Mat d) + k x)) ∞ (volume.restrict Q) := by
  simp only [applyMat_add]
  exact memLp_add_constant (HilbertVec.applyMat (nu • (1 : Mat d))) hk

private theorem gradient_flux_memHilbert {a : CoeffField d}
    (ha : MemLp (fun x => HilbertVec.applyMat (a x)) ∞ (volume.restrict Q))
    (u : H1Function Q) :
    MemHilbertVectorL2 Q (fun x => HilbertVec.ofVec (matVecMul (a x) (u.grad x))) := by
  have hu := memHilbertVectorL2_hilbertifyVecField u.grad_memVectorL2
  let ev : (HilbertVec d →L[ℝ] HilbertVec d) →L[ℝ] HilbertVec d →L[ℝ] HilbertVec d :=
    (ContinuousLinearMap.apply ℝ (HilbertVec d)).flip
  simpa only [ev, ContinuousLinearMap.flip_apply, ContinuousLinearMap.apply_apply,
    HilbertVec.applyMat_apply, hilbertifyVecField, HilbertVec.toVec_ofVec] using
      ev.memLp_of_bilin 2 ha hu

private theorem gradient_flux_memLp {a : CoeffField d}
    (ha : MemLp (fun x => HilbertVec.applyMat (a x)) ∞ (volume.restrict Q))
    (u : H1Function Q) :
    MemVectorL2 Q (fun x => matVecMul (a x) (u.grad x)) := by
  let T := HilbertVec.continuousLinearEquivVec d
  have h := T.toContinuousLinearMap.comp_memLp' (gradient_flux_memHilbert ha u)
  change MemLp (fun x => (HilbertVec.ofVec (matVecMul (a x) (u.grad x))).toVec)
    2 (volumeMeasureOn Q) at h
  simpa only [HilbertVec.toVec_ofVec] using h

private theorem matVecMul_sub_vec (a : Mat d) (p q : Vec d) :
    matVecMul a (p - q) = matVecMul a p - matVecMul a q := by
  rw [sub_eq_add_neg, matVecMul_add, matVecMul_neg, ← sub_eq_add_neg]

private theorem sub_flux_pairing {a b : CoeffField d} (u v w : H1Function Q)
    (ha : MemVectorL2 Q (fun x => matVecMul (a x) (u.grad x)))
    (hb : MemVectorL2 Q (fun x => matVecMul (b x) (v.grad x))) :
    (∫ x in Q, vecDot (matVecMul (a x) (u.grad x) - matVecMul (b x) (v.grad x)) (w.grad x)) =
      (∫ x in Q, vecDot (matVecMul (a x) (u.grad x)) (w.grad x)) -
        ∫ x in Q, vecDot (matVecMul (b x) (v.grad x)) (w.grad x) := by
  have h₁ := integrableOn_vecDot_of_memVectorL2 ha w.grad_memVectorL2
  have h₂ := integrableOn_vecDot_of_memVectorL2 hb w.grad_memVectorL2
  rw [← integral_sub h₁ h₂]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun x => by
    change vecDot (_ - _) _ = vecDot _ _ - vecDot _ _
    rw [sub_eq_add_neg, vecDot_add_left, vecDot_neg_left, ← sub_eq_add_neg]

/-- Comparison (iii). The constant depends only on the cube
and is a Poincaré constant for the Euclidean gradient norm. -/
theorem killedWeak_comparison_loads [NeZero d] (z : Vec d) (r : ℝ) :
    let Q := openCube z r
    ∃ C : ℝ, 0 ≤ C ∧
      (∀ w : H10Function Q,
        ‖w.toH1Function.toScalarL2‖ ≤ C * ‖w.toH1Function.gradToHilbertVectorL2‖) ∧
      ∀ {nu lam : ℝ}, 0 < nu → 0 ≤ lam →
      ∀ {k : CoeffField d}, (∀ᵐ x ∂volume.restrict Q, matTranspose (k x) = -k x) →
      MemLp (fun x => HilbertVec.applyMat (k x)) ∞ (volume.restrict Q) →
      ∀ (F₁ F₂ : ScalarL2 Q) (G₁ G₂ : HilbertVectorL2 Q) (u₁ u₂ : H10Function Q),
        IsMatrixDivFormWeakSolutionZerothOrderOn (fun x => nu • (1 : Mat d) + k x) Q
          u₁.toH1Function (fun x => F₁ x - lam * u₁.toH1Function.toFun x) (fun x => (G₁ x).toVec) →
        IsMatrixDivFormWeakSolutionZerothOrderOn (fun x => nu • (1 : Mat d) + k x) Q
          u₂.toH1Function (fun x => F₂ x - lam * u₂.toH1Function.toFun x) (fun x => (G₂ x).toVec) →
        nu * ‖(u₁.toH1Function - u₂.toH1Function).gradToHilbertVectorL2‖ ≤
          C * ‖F₁ - F₂‖ + ‖G₁ - G₂‖ := by
  dsimp only
  obtain ⟨C, hC, hP⟩ :=
    ZeroTraceSobolev.exists_poincare_constant (openCube_isOpenBoundedConvexDomain z r)
  have hP' (w : H10Function (openCube z r)) :
      ‖w.toH1Function.toScalarL2‖ ≤ C * ‖w.toH1Function.gradToHilbertVectorL2‖ := by
    simpa only [ZeroTraceSobolev.toL2_ofH10Function, ZeroTraceSobolev.gradient_ofH10Function]
      using hP (ZeroTraceSobolev.ofH10Function w)
  refine ⟨C, hC, hP', ?_⟩
  intro nu lam hnu hlam k hk hk_bound F₁ F₂ G₁ G₂ u₁ u₂ hu₁ hu₂
  let w := u₁ - u₂
  let W := w.toH1Function
  let a := fun x => nu • (1 : Mat d) + k x
  have ha := memLp_viscous_operator nu hk_bound
  have hw : W = u₁.toH1Function - u₂.toH1Function := rfl
  change nu * ‖W.gradToHilbertVectorL2‖ ≤ _
  have h := congrArg₂ Sub.sub (shifted_two_load_test F₁ G₁ hu₁ w)
    (shifted_two_load_test F₂ G₂ hu₂ w)
  have hmass :
      inner ℝ u₁.toH1Function.toScalarL2 W.toScalarL2 -
        inner ℝ u₂.toH1Function.toScalarL2 W.toScalarL2 = ‖W.toScalarL2‖ ^ 2 := by
    rw [← inner_sub_left,
      ← Homogenization.toScalarL2_sub, ← hw, real_inner_self_eq_norm_sq]
  have hflux := sub_flux_pairing u₁.toH1Function u₂.toH1Function W
    (gradient_flux_memLp ha u₁.toH1Function) (gradient_flux_memLp ha u₂.toH1Function)
  have hflux' :
      (∫ x in openCube z r,
        vecDot (matVecMul (a x) (u₁.toH1Function.grad x) -
          matVecMul (a x) (u₂.toH1Function.grad x)) (W.grad x)) =
        nu * ‖W.gradToHilbertVectorL2‖ ^ 2 := by
    rw [← killedWeak_gradient_energy hk W]
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun x => by
      change vecDot (_ - _) _ = vecDot (matVecMul (a x) (W.grad x)) _
      rw [hw, H1Function.sub_grad]
      dsimp only
      rw [matVecMul_sub_vec]
  have he :
      lam * ‖W.toScalarL2‖ ^ 2 + nu * ‖W.gradToHilbertVectorL2‖ ^ 2 =
        inner ℝ (F₁ - F₂) W.toScalarL2 - inner ℝ (G₁ - G₂) W.gradToHilbertVectorL2 := by
    simp only [inner_sub_left]
    rw [← hmass, ← hflux', hflux]
    change (_ - _ : ℝ) = _ - _ at h
    linear_combination h
  have hg := real_inner_le_norm (-(G₁ - G₂)) W.gradToHilbertVectorL2
  rw [inner_neg_left, norm_neg] at hg
  have hf := (real_inner_le_norm (F₁ - F₂) W.toScalarL2).trans
    (mul_le_mul_of_nonneg_left (hP' w) (norm_nonneg _))
  have hdiscount : 0 ≤ lam * ‖W.toScalarL2‖ ^ 2 :=
    mul_nonneg hlam (sq_nonneg _)
  rcases (norm_nonneg W.gradToHilbertVectorL2).eq_or_lt with hzero | hpos
  · rw [← hzero, mul_zero]
    exact add_nonneg (mul_nonneg hC (norm_nonneg _)) (norm_nonneg _)
  · apply (mul_le_mul_iff_right₀ hpos).1
    linarith only [he, hg, hf, hdiscount,
      show nu * ‖W.gradToHilbertVectorL2‖ ^ 2 =
        nu * ‖W.gradToHilbertVectorL2‖ * ‖W.gradToHilbertVectorL2‖ by ring,
      show ‖F₁ - F₂‖ * (C * ‖W.gradToHilbertVectorL2‖) =
        C * ‖F₁ - F₂‖ * ‖W.gradToHilbertVectorL2‖ by ring,
      add_mul (C * ‖F₁ - F₂‖) ‖G₁ - G₂‖ ‖W.gradToHilbertVectorL2‖]

private theorem coefficient_diff_pointwise_bound (nu₁ nu₂ : ℝ) (k₁ k₂ : Mat d) (p : Vec d) :
    ‖HilbertVec.ofVec (matVecMul ((nu₁ • (1 : Mat d) + k₁) -
      (nu₂ • (1 : Mat d) + k₂)) p)‖ ≤
      (|nu₁ - nu₂| + ‖HilbertVec.applyMat (k₁ - k₂)‖) * ‖HilbertVec.ofVec p‖ := by
  have heq : nu₁ • (1 : Mat d) + k₁ - (nu₂ • (1 : Mat d) + k₂) =
      (nu₁ - nu₂) • (1 : Mat d) + (k₁ - k₂) := by
    rw [sub_smul]
    abel
  rw [heq, add_matVecMul, matVecMul_smul_one]
  change ‖(HilbertVec.continuousLinearEquivVec d).symm
    ((nu₁ - nu₂) • p + matVecMul (k₁ - k₂) p)‖ ≤ _
  rw [map_add, map_smul]
  change ‖(nu₁ - nu₂) • HilbertVec.ofVec p +
    HilbertVec.applyMat (k₁ - k₂) (HilbertVec.ofVec p)‖ ≤ _
  apply (norm_add_le _ _).trans
  rw [norm_smul, Real.norm_eq_abs, add_mul]
  exact add_le_add_right ((HilbertVec.applyMat (k₁ - k₂)).le_opNorm _) _

private theorem gradient_flux_diff_bound {k₁ k₂ : CoeffField d} (nu₁ nu₂ : ℝ)
    (hk₁ : MemLp (fun x => HilbertVec.applyMat (k₁ x)) ∞ (volume.restrict Q))
    (hk₂ : MemLp (fun x => HilbertVec.applyMat (k₂ x)) ∞ (volume.restrict Q))
    (u : H1Function Q) :
    let a := fun x => (nu₁ • (1 : Mat d) + k₁ x) - (nu₂ • (1 : Mat d) + k₂ x)
    ∃ B : HilbertVectorL2 Q,
      (∀ᵐ x ∂volume.restrict Q, B x = HilbertVec.ofVec (matVecMul (a x) (u.grad x))) ∧
      ‖B‖ ≤ (|nu₁ - nu₂| +
        (eLpNorm (fun x => HilbertVec.applyMat (k₁ x - k₂ x)) ∞ (volume.restrict Q)).toReal) *
          ‖u.gradToHilbertVectorL2‖ := by
  intro a
  have ha : MemLp (fun x => HilbertVec.applyMat (a x)) ∞ (volume.restrict Q) := by
    rw [show (fun x => HilbertVec.applyMat (a x)) =
      (fun x => HilbertVec.applyMat (nu₁ • (1 : Mat d) + k₁ x)) -
        (fun x => HilbertVec.applyMat (nu₂ • (1 : Mat d) + k₂ x))
      from funext fun x => applyMat_sub _ _]
    exact (memLp_viscous_operator nu₁ hk₁).sub (memLp_viscous_operator nu₂ hk₂)
  have hk : MemLp (fun x => HilbertVec.applyMat (k₁ x - k₂ x)) ∞ (volume.restrict Q) := by
    rw [show (fun x => HilbertVec.applyMat (k₁ x - k₂ x)) =
      (fun x => HilbertVec.applyMat (k₁ x)) - (fun x => HilbertVec.applyMat (k₂ x))
      from funext fun x => applyMat_sub _ _]
    exact hk₁.sub hk₂
  let hb := gradient_flux_memHilbert ha u
  let B := toHilbertVectorL2 hb
  refine ⟨B, coeFn_toHilbertVectorL2 hb, Lp.norm_le_mul_norm_of_ae_le_mul ?_⟩
  have hess := ae_le_eLpNormEssSup (f := fun x => HilbertVec.applyMat (k₁ x - k₂ x))
    (μ := volume.restrict Q)
  filter_upwards [coeFn_toHilbertVectorL2 hb, u.coeFn_gradToHilbertVectorL2, hess]
    with x hx hxg hxk
  rw [hx, hxg]
  have hxk' := ENNReal.toReal_mono hk.eLpNorm_ne_top
    (by rwa [eLpNorm_exponent_top hk.aestronglyMeasurable] :
      ‖HilbertVec.applyMat (k₁ x - k₂ x)‖ₑ ≤
        eLpNorm (fun y => HilbertVec.applyMat (k₁ y - k₂ y)) ∞ (volume.restrict Q))
  rw [toReal_enorm] at hxk'
  exact (coefficient_diff_pointwise_bound nu₁ nu₂ (k₁ x) (k₂ x) (u.grad x)).trans
    (mul_le_mul_of_nonneg_right (add_le_add_right hxk' _) (norm_nonneg _))

/-- Comparison (i). The two solutions share the scalar and
divergence loads. The difference has zero trace on the comparison domain. -/
theorem killedWeak_comparison_coefficients (hQ : IsOpen Q) {nu₁ nu₂ lam : ℝ}
    (_hnu₁ : 0 < nu₁) (_hnu₂ : 0 < nu₂) (hlam : 0 ≤ lam)
    {k₁ k₂ : CoeffField d}
    (hk₁ : ∀ᵐ x ∂volume.restrict Q, matTranspose (k₁ x) = -k₁ x)
    (_hk₂ : ∀ᵐ x ∂volume.restrict Q, matTranspose (k₂ x) = -k₂ x)
    (hk₁_bound : MemLp (fun x => HilbertVec.applyMat (k₁ x)) ∞ (volume.restrict Q))
    (hk₂_bound : MemLp (fun x => HilbertVec.applyMat (k₂ x)) ∞ (volume.restrict Q))
    (F : ScalarL2 Q) (G : HilbertVectorL2 Q) (u₁ u₂ : H1Function Q)
    (hu₁ : IsMatrixDivFormWeakSolutionZerothOrderOn (fun x => nu₁ • (1 : Mat d) + k₁ x) Q
      u₁ (fun x => F x - lam * u₁.toFun x) (fun x => (G x).toVec))
    (hu₂ : IsMatrixDivFormWeakSolutionZerothOrderOn (fun x => nu₂ • (1 : Mat d) + k₂ x) Q
      u₂ (fun x => F x - lam * u₂.toFun x) (fun x => (G x).toVec))
    (htrace : MemH10 Q (u₁ - u₂).toFun) :
    nu₁ * ‖(u₁ - u₂).gradToHilbertVectorL2‖ ≤ (|nu₁ - nu₂| +
      (eLpNorm (fun x => HilbertVec.applyMat (k₁ x - k₂ x)) ∞ (volume.restrict Q)).toReal) *
        ‖u₂.gradToHilbertVectorL2‖ := by
  obtain ⟨w, hw⟩ := htrace
  let W := w.toH1Function
  have hwg : W.grad =ᵐ[volume.restrict Q] (u₁ - u₂).grad :=
    h1grad_ae_eq_of_toFun_ae_eq hQ (Filter.Eventually.of_forall (congrFun hw))
  have hwL : W.gradToHilbertVectorL2 = (u₁ - u₂).gradToHilbertVectorL2 := by
    apply Lp.ext
    filter_upwards [W.coeFn_gradToHilbertVectorL2, (u₁ - u₂).coeFn_gradToHilbertVectorL2, hwg]
      with x hx hy hxy
    exact hx.trans ((congrArg HilbertVec.ofVec hxy).trans hy.symm)
  rw [← hwL]
  let a₁ := fun x => nu₁ • (1 : Mat d) + k₁ x
  let a₂ := fun x => nu₂ • (1 : Mat d) + k₂ x
  obtain ⟨B, hB, hBn⟩ := gradient_flux_diff_bound nu₁ nu₂ hk₁_bound hk₂_bound u₂
  have hflux := sub_flux_pairing u₁ u₂ W
    (gradient_flux_memLp (memLp_viscous_operator nu₁ hk₁_bound) u₁)
    (gradient_flux_memLp (memLp_viscous_operator nu₂ hk₂_bound) u₂)
  have hsplit :
      (∫ x in Q, vecDot (matVecMul (a₁ x) (u₁.grad x) -
        matVecMul (a₂ x) (u₂.grad x)) (W.grad x)) =
        nu₁ * ‖W.gradToHilbertVectorL2‖ ^ 2 + inner ℝ B W.gradToHilbertVectorL2 := by
    rw [← killedWeak_gradient_energy hk₁ W, ← vector_pairing]
    have h₁ := integrableOn_vecDot_of_memVectorL2
      (gradient_flux_memLp (memLp_viscous_operator nu₁ hk₁_bound) W) W.grad_memVectorL2
    have h₂ : IntegrableOn (fun x => vecDot (B x).toVec (W.grad x)) Q := by
      have h := (HilbertVec.continuousLinearEquivVec d).toContinuousLinearMap.comp_memLp'
        (Lp.memLp B)
      exact integrableOn_vecDot_of_memVectorL2 h W.grad_memVectorL2
    rw [← integral_add h₁ h₂]
    apply integral_congr_ae
    filter_upwards [hwg, hB] with x hx hxB
    change vecDot (_ - _) _ = vecDot (matVecMul (a₁ x) (W.grad x)) _ + vecDot (B x).toVec _
    rw [hxB, HilbertVec.toVec_ofVec, hx, H1Function.sub_grad]
    dsimp only
    rw [← vecDot_add_left, matVecMul_sub_vec, sub_matVecMul, sub_add_sub_cancel]
  have hmass : inner ℝ u₁.toScalarL2 W.toScalarL2 - inner ℝ u₂.toScalarL2 W.toScalarL2 =
      ‖W.toScalarL2‖ ^ 2 := by
    rw [← inner_sub_left, ← Homogenization.toScalarL2_sub, ← toScalarL2_congr hw,
      real_inner_self_eq_norm_sq]
  have he : lam * ‖W.toScalarL2‖ ^ 2 + nu₁ * ‖W.gradToHilbertVectorL2‖ ^ 2 =
      - inner ℝ B W.gradToHilbertVectorL2 := by
    have h := congrArg₂ Sub.sub (shifted_two_load_test F G hu₁ w)
      (shifted_two_load_test F G hu₂ w)
    change (_ - _ : ℝ) = _ - _ at h
    rw [← hmass, ← add_eq_zero_iff_eq_neg, add_assoc, ← hsplit, hflux]
    linear_combination h
  have hb := real_inner_le_norm (-B) W.gradToHilbertVectorL2
  rw [inner_neg_left, norm_neg] at hb
  have hbound := hb.trans (mul_le_mul_of_nonneg_right hBn (norm_nonneg _))
  have hdiscount : 0 ≤ lam * ‖W.toScalarL2‖ ^ 2 := mul_nonneg hlam (sq_nonneg _)
  rcases (norm_nonneg W.gradToHilbertVectorL2).eq_or_lt with hzero | hpos
  · rw [← hzero, mul_zero]
    positivity
  · apply (mul_le_mul_iff_right₀ hpos).1
    linarith only [he, hbound, hdiscount,
      show nu₁ * ‖W.gradToHilbertVectorL2‖ ^ 2 =
        nu₁ * ‖W.gradToHilbertVectorL2‖ * ‖W.gradToHilbertVectorL2‖ by ring]

end SpontaneousStochasticity.Resolvent
