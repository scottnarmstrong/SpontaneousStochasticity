module

public import SpontaneousStochasticity.Interfaces.Dirmean
public import SpontaneousStochasticity.Resolvent.Killed.Variational
import Homogenization.Sobolev.H1.Algebra.H1Function

/-! # The affine-trace and forced decomposition on a child cell -/

public section

namespace SpontaneousStochasticity.LocalBlock

open MeasureTheory Homogenization
open Algsuperdiff.Section4.Support
open DivergenceFormProcess.Form ZeroTraceSobolev

private noncomputable def localBlock_weakTestLinear {d : ℕ} {Q : Set (Vec d)}
    {A : CoeffField d} {ν B : ℝ} (hA : IsEllipticFieldOn ν B Q A)
    (t : H10Function Q) : H1Function Q →ₗ[ℝ] ℝ where
  toFun u := ∫ x in Q, vecDot (matVecMul (A x) (u.grad x)) (t.toH1Function.grad x)
  map_add' u v := by
    change (∫ x in Q, vecDot (matVecMul (A x) ((u + v).grad x)) _) = _
    simp only [H1Function.add_grad, matVecMul_add, vecDot_add_left]
    exact integral_add
      (integrableOn_vecDot_of_memVectorL2
        (memVectorL2_matVecMul_of_isEllipticFieldOn hA u.grad_memVectorL2)
        t.toH1Function.grad_memVectorL2)
      (integrableOn_vecDot_of_memVectorL2
        (memVectorL2_matVecMul_of_isEllipticFieldOn hA v.grad_memVectorL2)
        t.toH1Function.grad_memVectorL2)
  map_smul' c u := by
    simp only [H1Function.smul_grad, matVecMul_smul, vecDot_smul_left, integral_const_mul,
      RingHom.id_apply, smul_eq_mul]

/-- The zero-discount variational solution with divergence load has a
zero-trace representative with the sign convention of the cell equation. -/
theorem localBlock_exists_forcedDirichlet {d : ℕ} [NeZero d] {Q : Set (Vec d)}
    (hQ : IsOpenBoundedConvexDomain Q) {A : CoeffField d} {ν B : ℝ}
    (hν : 0 < ν) (hA : IsEllipticFieldOn ν B Q A)
    (F : Vec d → Vec d) (hF : MemVectorL2 Q F) :
    ∃ w : H10Function Q, IsDivFormWeakSolutionOn A Q w.toH1Function F := by
  let G := toHilbertVectorL2OfVecField hF
  obtain ⟨w, hw⟩ := Resolvent.killed_exists_h10_lift hQ
    (Resolvent.killedLoadSolution hQ hν (le_refl 0) hA (0, G))
  refine ⟨w, fun t => ?_⟩
  have ht := (Resolvent.killedLoadSolution_spec hQ hν (le_refl 0) hA 0 G
    (ofH10Function w)).2 hw (ofH10Function t)
  rw [zero_mul, zero_add, inner_zero_left, zero_sub,
    Resolvent.killed_coefficientPairing_lifts, gradient_ofH10Function] at ht
  change _ = -inner ℝ (toHilbertVectorL2OfVecField hF)
    (toHilbertVectorL2OfVecField t.toH1Function.grad_memVectorL2) at ht
  rw [inner_toHilbertVectorL2OfVecField_eq_integral] at ht
  exact ht

/-- Subtracting the affine-trace potentials and the zero-trace force
solution from the original solution gives the harmonic remainder.
The affine trace includes its intercept. The same statement applies directly to the
transposed operator. -/
theorem localBlock_dirichletSplit {d : ℕ} [NeZero d] {Q : Set (Vec d)}
    (hQ : IsOpenBoundedConvexDomain Q) {A : CoeffField d} {ν B : ℝ}
    (hν : 0 < ν) (hA : IsEllipticFieldOn ν B Q A)
    (u : H1Function Q) (F : Vec d → Vec d) (hF : MemVectorL2 Q F)
    (hu : IsDivFormWeakSolutionOn A Q u F)
    (p : Vec d) (c : ℝ) (v : Fin d → H1Function Q)
    (hv : ∀ i, Interfaces.Dirmean.isDirichletCellPotential Q A (basisVec i) (v i))
    (hconst : H1Function Q) (hc : ∀ x, hconst.toFun x = c)
    (hcg : ∀ x, hconst.grad x = 0) :
    ∃ (η : H1Function Q) (w : H10Function Q),
      IsDivFormWeakSolutionOn A Q η 0 ∧ IsDivFormWeakSolutionOn A Q w.toH1Function F ∧
      u = (∑ i, p i • v i) + η + w.toH1Function + hconst ∧
      ∃ (g : H1Function Q), (∀ x, g.toFun x = u.toFun x - vecDot p x - c) ∧
        HasZeroTraceDifferenceOn Q η g := by
  obtain ⟨w, hw⟩ := localBlock_exists_forcedDirichlet hQ hν hA F hF
  choose h hfun hgrad htrace using fun i => (hv i).1
  choose w₀ hval hgr using htrace
  let V := ∑ i, p i • v i
  let H := ∑ i, p i • h i
  have hsum (S : Finset (Fin d)) :
      ∃ W : H10Function Q, W.toH1Function = ∑ i ∈ S, p i • (w₀ i).toH1Function := by
    classical
    induction S using Finset.induction_on with
    | empty => exact ⟨0, Finset.sum_empty.symm⟩
    | insert i S hi hS =>
      obtain ⟨W, hW⟩ := hS
      refine ⟨p i • w₀ i + W, ?_⟩
      change p i • (w₀ i).toH1Function + W.toH1Function = _
      rw [hW, Finset.sum_insert hi]
  obtain ⟨W₀, hW₀⟩ := hsum Finset.univ
  let η := u - V - w.toH1Function - hconst
  let g := u - H - hconst
  have hV : V = H + W₀.toH1Function := by
    classical
    have hh (i : Fin d) : v i = h i + (w₀ i).toH1Function := by
      exact H1Function.ext (funext (hval i)) (funext (hgr i))
    simp only [V, H, hh, smul_add, Finset.sum_add_distrib,
      hW₀]
  refine ⟨η, w, ?_, hw, ?_, g, ?_, ?_⟩
  · intro t
    let T := localBlock_weakTestLinear hA t
    have huv : T u = T w.toH1Function := (hu t).trans (hw t).symm
    have hV₀ : T V = 0 := by
      simp only [V, map_sum, map_smul, smul_eq_mul]
      apply Finset.sum_eq_zero
      intro i _
      have hi := (hv i).2 t
      simp only [Pi.zero_apply, vecDot_zero_left, integral_zero, neg_zero] at hi
      exact mul_eq_zero_of_right _ hi
    have hc₀ : T hconst = 0 := by
      simp only [T, localBlock_weakTestLinear, LinearMap.coe_mk, AddHom.coe_mk,
        hcg, matVecMul_zero, vecDot_zero_left, integral_zero]
    change T η = _
    simp only [η, map_sub, hV₀, hc₀, huv, sub_zero, sub_self,
      Pi.zero_apply, vecDot_zero_left, integral_zero, neg_zero]
  · dsimp [η, V]
    abel
  · intro x
    have hsum : H.toFun x = ∑ i, p i * x i := by
      have hh (i : Fin d) : (h i).toFun x = x i := by
        rw [hfun]
        simp [vecDot, basisVec, Pi.single_apply]
      simp [H, H1Function.sum_toFun, H1Function.smul_toFun, hh]
    simp only [g, H1Function.sub_toFun, hsum, hc, vecDot]
  · let W : H10Function Q := -W₀ - w
    have hW : W.toH1Function = -W₀.toH1Function - w.toH1Function := by
      change (-1 : ℝ) • W₀.toH1Function + (-1 : ℝ) • w.toH1Function = _
      simp [sub_eq_add_neg]
    have hη : η = g + W.toH1Function := by
      rw [hW]
      dsimp only [η, g]
      rw [hV]
      abel
    exact ⟨W, fun x => congrArg (fun v : H1Function Q => v.toFun x) hη,
      fun x => congrArg (fun v : H1Function Q => v.grad x) hη⟩

end SpontaneousStochasticity.LocalBlock
