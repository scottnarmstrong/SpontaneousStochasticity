module

public import SpontaneousStochasticity.Statements.Defs.CurrentWithDivergence
public import Homogenization.Sobolev.Foundations.CoerciveH1
public import Homogenization.Sobolev.L2Ambient
import SpontaneousStochasticity.Energyform.TestExtension
import SpontaneousStochasticity.Twoform.Flux
import Homogenization.Sobolev.H1.Algebra.H1Function
import Homogenization.Ambient.BlockMatrix

/-! # The cutoff energy identity before taking the viscosity limit -/

public section

namespace SpontaneousStochasticity.Domain

open Energyform Filter Function Homogenization MeasureTheory Set TopologicalSpace
open scoped Distributions ENNReal

variable {d : ℕ}

private theorem domain_viscous_skew_diagonal {κ : Mat d} (hκ : matTranspose κ = -κ)
    (p : Vec d) : vecDot (matVecMul κ p) p = 0 := by
  have he : vecDot (matVecMul κ p) p = -vecDot (matVecMul κ p) p := by
    conv_lhs => rw [← vecDot_matVecMul_transpose, hκ, neg_matVecMul, vecDot_neg_right, vecDot_comm]
  linarith only [he]

private theorem domain_supported_integral_eq {G W : Set (Vec d)} (hWG : W ⊆ G)
    {F : Vec d → ℝ} (hF : ∀ x ∉ W, F x = 0) : ∫ x in W, F x = ∫ x in G, F x := by
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero hF,
    setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => hF x (fun H => hx (hWG H)))]

/-- Testing the viscous weak equation with the compact H¹ function
`χ vν` gives the local energy balance. -/
theorem domain_viscous_defect_balance {G W : Opens (Vec d)} (hWG : W ≤ G)
    (w : H1Function (G : Set (Vec d))) (ν : ℝ) (κ : Vec d → Mat d)
    (hκ : ∀ x, matTranspose (κ x) = -κ x) (f v : ScalarL2 (G : Set (Vec d)))
    (hw : w.toScalarL2 = v) (J : CurrentWithDivergence W)
    (hJ : ∀ᵐ x ∂volume.restrict (W : Set (Vec d)), J.1.1 x =
      HilbertVec.ofVec (matVecMul (ν • (1 : Mat d) + κ x) (w.grad x)))
    (hdiv : ∀ᵐ x ∂volume.restrict (W : Set (Vec d)), J.1.2 x = f x - v x)
    (χ : 𝓓(G, ℝ)) (hχW : tsupport (⇑χ) ⊆ (W : Set (Vec d))) :
    let ψ (x : Vec d) (i : Fin d) := v x * fderiv ℝ (⇑χ) x (basisVec i)
    (∫ x in (G : Set (Vec d)), χ x * ν * vecNormSq (w.grad x)) =
      -(∫ x in (G : Set (Vec d)), χ x * v x * (v x - f x)) -
      ν * (∫ x in (G : Set (Vec d)), vecDot (w.grad x) (ψ x)) -
      ∫ x in (G : Set (Vec d)), vecDot (matVecMul (κ x) (w.grad x)) (ψ x) := by
  intro ψ
  let V := w.restrict W.isOpen hWG
  let z := V.mulContDiffHasCompactSupport χ.contDiff χ.hasCompactSupport
  let F (x : Vec d) : Vec d := fun i => J.1.1 x i
  have hF : MemVectorL2 (W : Set (Vec d)) F :=
    (HilbertVec.continuousLinearEquivVec d).toContinuousLinearMap.comp_memLp' (Lp.memLp J.1.1)
  have hz : tsupport (⇑z) ⊆ tsupport (⇑χ) := by
    rw [show (⇑z : Vec d → ℝ) = fun x => χ x * V x from
      V.mulContDiffHasCompactSupport_toFun χ.contDiff χ.hasCompactSupport]
    exact closure_mono (support_mul_subset_left _ _)
  have hzC := χ.hasCompactSupport.of_isClosed_subset (isClosed_tsupport (f := ⇑z)) hz
  have H := energyform_weak_test_extension W (⇑J.1.2) F
    (fun K _ hK => ⟨(Lp.memLp _).mono_measure (Measure.restrict_mono hK le_rfl),
      fun i => (hF.eval i).mono_measure (Measure.restrict_mono hK le_rfl)⟩)
    (fun φ => (J.2 φ).symm) z hzC (hz.trans hχW)
  have hμ : volume.restrict (W : Set (Vec d)) ≤ volume.restrict (G : Set (Vec d)) :=
    Measure.restrict_mono hWG le_rfl
  have hV : (⇑v : Vec d → ℝ) =ᵐ[volume.restrict (W : Set (Vec d))] ⇑w := by
    rw [← hw]
    exact w.coeFn_toScalarL2.filter_mono (ae_mono hμ)
  let A (x : Vec d) := χ x * ν * vecNormSq (w.grad x)
  let B (x : Vec d) := vecDot (w.grad x) (ψ x)
  let C (x : Vec d) := vecDot (matVecMul (κ x) (w.grad x)) (ψ x)
  let R (x : Vec d) := χ x * v x * (v x - f x)
  have hwEq : (fun x => vecDot (F x) (z.grad x)) =ᵐ[volume.restrict (W : Set (Vec d))]
      fun x => A x + ν * B x + C x := by
    filter_upwards [hJ, hV] with x hx hv
    have hg : z.grad x = χ x • w.grad x + ψ x := by
      funext i
      rw [H1Function.mulContDiffHasCompactSupport_grad]
      change χ x * w.grad x i + w x * fderiv ℝ (⇑χ) x (basisVec i) =
        χ x * w.grad x i + v x * fderiv ℝ (⇑χ) x (basisVec i)
      rw [hv]
    have hFx : F x = matVecMul (ν • (1 : Mat d) + κ x) (w.grad x) := by
      funext i
      change J.1.1 x i = _
      rw [hx]
    rw [hFx, hg, Twoform.twoform_matVecMul_viscous, vecDot_add_right, vecDot_smul_right,
      vecDot_add_left, vecDot_add_left, vecDot_smul_left, vecDot_smul_left,
      domain_viscous_skew_diagonal (hκ x), add_zero]
    change χ x * (ν * vecDot (w.grad x) (w.grad x)) + (ν * B x + C x) =
      χ x * ν * vecDot (w.grad x) (w.grad x) + ν * B x + C x
    ring
  have hR : (fun x => J.1.2 x * z x) =ᵐ[volume.restrict (W : Set (Vec d))] fun x => -R x := by
    filter_upwards [hdiv, hV] with x hx hv
    change J.1.2 x * (χ x * w x) = _
    rw [hx, ← hv]
    dsimp only [R]
    ring
  have hχ : MemLp (⇑χ) ∞ (volume.restrict (W : Set (Vec d))) :=
    χ.continuous.memLp_of_hasCompactSupport χ.hasCompactSupport
  have hA : IntegrableOn A (W : Set (Vec d)) volume := by
    let T (x : Vec d) := vecDot (w.grad x) (w.grad x)
    have hT : IntegrableOn T (W : Set (Vec d)) volume :=
      integrableOn_vecDot_of_memVectorL2 V.grad_memVectorL2 V.grad_memVectorL2
    have HH : MemLp (fun x => χ x * (ν * T x)) 1 (volume.restrict (W : Set (Vec d))) :=
      hχ.fun_mul (r := 1) ((memLp_one_iff_integrable.mpr hT).const_mul ν)
    apply memLp_one_iff_integrable.mp
    refine MemLp.ae_eq (f := fun x => χ x * (ν * T x)) (Eventually.of_forall fun x => ?_) HH
    change χ x * (ν * vecNormSq (w.grad x)) = χ x * ν * vecNormSq (w.grad x)
    exact (mul_assoc ..).symm
  have hψ : MemVectorL2 (W : Set (Vec d)) ψ := by
    apply MemLp.of_eval
    intro i
    let D (x : Vec d) := fderiv ℝ (⇑χ) x (basisVec i)
    have hCD : ContDiff ℝ (⊤ : ℕ∞) D :=
      (χ.contDiff.fderiv_right (by simp)).clm_apply contDiff_const
    have hDi : MemLp D ∞ (volume.restrict (W : Set (Vec d))) :=
      hCD.continuous.memLp_of_hasCompactSupport (χ.hasCompactSupport.fderiv_apply ℝ (basisVec i))
    exact ((Lp.memLp v).mono_measure hμ).fun_mul (r := 2) hDi
  have hB : IntegrableOn (fun x => ν * B x) (W : Set (Vec d)) volume :=
    (integrableOn_vecDot_of_memVectorL2 V.grad_memVectorL2 hψ).const_mul ν
  have hC : IntegrableOn C (W : Set (Vec d)) volume := by
    refine ((integrableOn_vecDot_of_memVectorL2 hF z.grad_memVectorL2).sub (hA.add hB)).congr ?_
    exact hwEq.mono fun x hx => by
      change vecDot (F x) (z.grad x) - (A x + ν * B x) = C x
      change vecDot (F x) (z.grad x) = A x + ν * B x + C x at hx
      rw [hx, add_sub_cancel_left]
  rw [integral_congr_ae hR, integral_neg, integral_congr_ae hwEq,
    integral_add (f := fun x => A x + ν * B x) (g := C) (hA.add hB) hC,
    integral_add (f := A) (g := fun x => ν * B x) hA hB, integral_const_mul] at H
  have hχzero (x : Vec d) (hx : x ∉ (W : Set (Vec d))) : χ x = 0 :=
    image_eq_zero_of_notMem_tsupport (fun h => hx (hχW h))
  have hψzero (x : Vec d) (hx : x ∉ (W : Set (Vec d))) : ψ x = 0 := by
    funext i
    change v x * fderiv ℝ (⇑χ) x (basisVec i) = 0
    rw [fderiv_of_notMem_tsupport ℝ (fun h => hx (hχW h)), zero_apply, mul_zero]
  rw [domain_supported_integral_eq hWG (F := A) (fun x hx => by simp only [A, hχzero x hx, zero_mul]),
    domain_supported_integral_eq hWG (F := B) (fun x hx => by simp only [B, hψzero x hx, vecDot_zero_right]),
    domain_supported_integral_eq hWG (F := C) (fun x hx => by simp only [C, hψzero x hx, vecDot_zero_right]),
    domain_supported_integral_eq hWG (F := R) (fun x hx => by simp only [R, hχzero x hx, zero_mul])] at H
  change (∫ x in (G : Set (Vec d)), A x) =
    -(∫ x in (G : Set (Vec d)), R x) - ν * (∫ x in (G : Set (Vec d)), B x) -
      ∫ x in (G : Set (Vec d)), C x
  linarith only [H]

end SpontaneousStochasticity.Domain
