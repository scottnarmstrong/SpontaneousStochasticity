module

public import Homogenization.Sobolev.Foundations.CubeDirichletH2.Definitions
public import Homogenization.Sobolev.Foundations.CubeDirichletH2.Regularity
import Homogenization.Sobolev.H1.Algebra.H10Function

/-! # Strong stability of the cell Dirichlet Hessian -/

public section

namespace SpontaneousStochasticity.Cellpair

open Homogenization MeasureTheory CubeDirichletWeakPoissonProblem

private theorem cellpair_h10_grad_sub {d : ℕ} {U : Set (Vec d)}
    (u v : H10Function U) (x : Vec d) :
    (u - v).toH1Function.grad x = u.toH1Function.grad x - v.toH1Function.grad x := by
  change (u.toH1Function + (-1 : ℝ) • v.toH1Function).grad x = _
  rw [H1Function.add_grad, H1Function.smul_grad]
  simp [sub_eq_add_neg]

private theorem cellpair_dirichlet_sub {d : ℕ} (Q : Homogenization.TriadicCube d)
    {u v : H10Function (openCubeSet Q)} {f g : Vec d → ℝ}
    (hf : MemScalarL2 (openCubeSet Q) f) (hg : MemScalarL2 (openCubeSet Q) g)
    (hu : CubeDirichletWeakPoissonProblem Q u f)
    (hv : CubeDirichletWeakPoissonProblem Q v g) :
    CubeDirichletWeakPoissonProblem Q (u - v) (f - g) := by
  intro φ
  simp only [cellpair_h10_grad_sub, Pi.sub_apply]
  have he (x : Vec d) : vecDot (u.toH1Function.grad x - v.toH1Function.grad x)
        (φ.toH1Function.grad x) = vecDot (u.toH1Function.grad x) (φ.toH1Function.grad x) -
          vecDot (v.toH1Function.grad x) (φ.toH1Function.grad x) := by
    simp only [sub_eq_add_neg, vecDot_add_left, vecDot_neg_left]
  simp_rw [he]
  rw [integral_sub (f := fun x => vecDot (u.toH1Function.grad x) (φ.toH1Function.grad x))
    (g := fun x => vecDot (v.toH1Function.grad x) (φ.toH1Function.grad x))
      (integrableOn_vecDot_of_memVectorL2 u.toH1Function.grad_memVectorL2
        φ.toH1Function.grad_memVectorL2)
      (integrableOn_vecDot_of_memVectorL2 v.toH1Function.grad_memVectorL2
        φ.toH1Function.grad_memVectorL2),
    integral_congr_ae (Filter.Eventually.of_forall fun x => sub_mul (f x) (g x)
      (φ.toH1Function.toFun x)),
    integral_sub (f := fun x => f x * φ.toH1Function.toFun x)
      (g := fun x => g x * φ.toH1Function.toFun x)
      (hf.integrable_mul φ.toH1Function.memL2) (hg.integrable_mul φ.toH1Function.memL2)]
  exact congrArg₂ HSub.hSub (hu φ) (hv φ)

private theorem cellpair_hessian_sub_ae_eq {d : ℕ} (Q : Homogenization.TriadicCube d)
    {u v : H10Function (openCubeSet Q)}
    (H : HasWeakHessianOn (openCubeSet Q) u.toH1Function)
    (G : HasWeakHessianOn (openCubeSet Q) v.toH1Function)
    (E : HasWeakHessianOn (openCubeSet Q) (u - v).toH1Function) (i j : Fin d) :
    E.hess i j =ᵐ[volumeMeasureOn (openCubeSet Q)] H.hess i j - G.hess i j := by
  let U := openCubeSet Q
  have hm := (H.hess_memL2 i j).sub (G.hess_memL2 i j)
  refine HasWeakPartialDerivOn.ae_eq (isOpen_openCubeSet Q)
    (locallyIntegrableOn_of_locallyIntegrable_restrict
      ((E.hess_memL2 i j).locallyIntegrable (by norm_num)))
    (locallyIntegrableOn_of_locallyIntegrable_restrict (hm.locallyIntegrable (by norm_num)))
    (E.weak_second i j) ?_
  intro φ hφ hc hs
  have hφm : MemScalarL2 U φ :=
    (hφ.continuous.memLp_of_hasCompactSupport hc).restrict U
  have hDm : MemScalarL2 U (fun x => fderiv ℝ φ x (basisVec j)) := by
    have hcont := (hφ.continuous_fderiv (by simp)).clm_apply
      (continuous_const (y := basisVec j))
    exact (hcont.memLp_of_hasCompactSupport (hc.fderiv_apply (𝕜 := ℝ) (basisVec j))).restrict U
  calc
    _ = (∫ x in U, u.toH1Function.grad x i * fderiv ℝ φ x (basisVec j)) -
        (∫ x in U, v.toH1Function.grad x i * fderiv ℝ φ x (basisVec j)) := by
      simp only [cellpair_h10_grad_sub, Pi.sub_apply, sub_mul]
      exact integral_sub ((u.toH1Function.gradMemL2 i).integrable_mul hDm)
        ((v.toH1Function.gradMemL2 i).integrable_mul hDm)
    _ = -(∫ x in U, (H.hess i j - G.hess i j) x * φ x) := by
      rw [H.weak_second i j φ hφ hc hs, G.weak_second i j φ hφ hc hs]
      simp only [Pi.sub_apply, sub_mul]
      rw [integral_sub (f := fun x => H.hess i j x * φ x) (g := fun x => G.hess i j x * φ x)
        ((H.hess_memL2 i j).integrable_mul hφm)
        ((G.hess_memL2 i j).integrable_mul hφm)]
      ring

/-- The existing rough Dirichlet regularity estimate implies continuity of
the Hessian in each coordinate under strong convergence of the forcing. -/
theorem norm_cellpair_hessian_sub_le {d : ℕ} [NeZero d]
    (Q : Homogenization.TriadicCube d) {u v : H10Function (openCubeSet Q)}
    {f g : Vec d → ℝ} (hf : MemScalarL2 (openCubeSet Q) f) (hg : MemScalarL2 (openCubeSet Q) g)
    (hu : CubeDirichletWeakPoissonProblem Q u f) (hv : CubeDirichletWeakPoissonProblem Q v g)
    (H : HasWeakHessianOn (openCubeSet Q) u.toH1Function)
    (G : HasWeakHessianOn (openCubeSet Q) v.toH1Function) (i j : Fin d) :
    ‖H.hessCoordToScalarL2 i j - G.hessCoordToScalarL2 i j‖ ≤
      cubeDirichletH2RegularityVolumeL2ConstantExact d * ‖toScalarL2 hf - toScalarL2 hg‖ := by
  let U := openCubeSet Q
  have hfg := hf.sub hg
  obtain ⟨E, hE⟩ := (CubeDirichletWeakPoissonProblem.cubeDirichletH2RegularityVolumeL2Exact Q).2
    (u - v) (f - g) (memL2On_openCubeSet_normalizedCubeMeasure hfg)
    (cellpair_dirichlet_sub Q hf hg hu hv)
  have he : E.hessCoordToScalarL2 i j = H.hessCoordToScalarL2 i j - G.hessCoordToScalarL2 i j := by
    apply Lp.ext
    filter_upwards [coeFn_toScalarL2 (E.hess_memL2 i j),
      coeFn_toScalarL2 (H.hess_memL2 i j), coeFn_toScalarL2 (G.hess_memL2 i j),
      Lp.coeFn_sub (H.hessCoordToScalarL2 i j) (G.hessCoordToScalarL2 i j),
      cellpair_hessian_sub_ae_eq Q H G E i j] with x h₁ h₂ h₃ h₄ h₅
    rw [h₄, Pi.sub_apply]
    change toScalarL2 (E.hess_memL2 i j) x =
      toScalarL2 (H.hess_memL2 i j) x - toScalarL2 (G.hess_memL2 i j) x
    rw [h₁, h₂, h₃, h₅]
    rfl
  have hscalar : toScalarL2 hfg = toScalarL2 hf - toScalarL2 hg := hf.toLp_sub hg
  rw [← he, ← hscalar]
  refine le_trans ?_ hE
  unfold HasWeakHessianOn.hessianCoordL2NormSum
  exact (Finset.single_le_sum (fun k _ => norm_nonneg (E.hessCoordToScalarL2 i k))
      (Finset.mem_univ j)).trans
    (Finset.single_le_sum (fun k _ => Finset.sum_nonneg fun l _ =>
      norm_nonneg (E.hessCoordToScalarL2 k l)) (Finset.mem_univ i))

end SpontaneousStochasticity.Cellpair
