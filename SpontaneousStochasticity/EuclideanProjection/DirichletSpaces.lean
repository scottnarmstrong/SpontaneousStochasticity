module

public import SpontaneousStochasticity.Statements.Defs.ScalarGradient
public import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
public import Homogenization.Sobolev.W1p.ZeroExtensionGraph
public import Homogenization.Sobolev.L2Ambient
public import Homogenization.PDE.DirichletRHS
import Homogenization.Sobolev.Foundations.CubeCalderonZygmund.H10Adjoint

/-!
# Dirichlet gradient subspaces of whole-space Euclidean L²

We embed the gradients of zero-trace functions by zero extension. The weak
Dirichlet equation identifies the orthogonal projection onto their closed span.
-/

public section

namespace SpontaneousStochasticity.EuclideanProjection

open Homogenization MeasureTheory
open scoped ENNReal InnerProductSpace

noncomputable section

/-- Whole-space L² with the spatial carrier and fiber norm of `ScalarGradient`. -/
abbrev SpatialVectorL2 (d : ℕ) :=
  Lp (EuclideanSpace ℝ (Fin d)) 2 (volume : Measure (Vec d))

private theorem memLp_dirichletGradient {d : ℕ} {U : Set (Vec d)}
    (hU : MeasurableSet U) (u : H10Function U) :
    MemLp (U.indicator (hilbertifyVecField u.toH1Function.grad)) 2 volume :=
  (memLp_indicator_iff_restrict hU).mpr
    (memHilbertVectorL2_hilbertifyVecField u.toH1Function.grad_memVectorL2)

/-- The zero extension of a Dirichlet gradient as an element of global L². -/
def dirichletGradient {d : ℕ} {U : Set (Vec d)}
    (hU : MeasurableSet U) (u : H10Function U) : SpatialVectorL2 d :=
  (memLp_dirichletGradient hU u).toLp _

/-- The spatial representative of the zero-extended gradient. -/
theorem coe_dirichletGradient {d : ℕ} {U : Set (Vec d)} (hU : MeasurableSet U)
    (u : H10Function U) :
    dirichletGradient hU u =ᵐ[volume] U.indicator (hilbertifyVecField u.toH1Function.grad) :=
  (memLp_dirichletGradient hU u).coeFn_toLp

/-- The closed span of zero-extended gradients from an open domain. -/
@[expose] def dirichletGradientSpace {d : ℕ} (U : Set (Vec d)) (hU : IsOpen U) :
    ClosedSubmodule ℝ (SpatialVectorL2 d) :=
  (Submodule.span ℝ (Set.range (dirichletGradient hU.measurableSet))).closure

/-- Zero extension into an open superset preserves the embedded gradient. -/
private theorem dirichletGradient_extend {d : ℕ} {U V : Set (Vec d)}
    (hU : IsOpen U) (hV : IsOpen V) (hUV : U ⊆ V) (u : H10Function U) :
    dirichletGradient hV.measurableSet
        (u.extendByZeroToOpenSuperset hU.measurableSet hV hUV) =
      dirichletGradient hU.measurableSet u := by
  apply Lp.ext
  filter_upwards [coe_dirichletGradient hV.measurableSet
    (u.extendByZeroToOpenSuperset hU.measurableSet hV hUV),
    coe_dirichletGradient hU.measurableSet u] with x hxV hxU
  rw [hxV, hxU, H10Function.extendByZeroToOpenSuperset_grad]
  by_cases hx : x ∈ U
  · simp only [Set.indicator_of_mem hx, Set.indicator_of_mem (hUV hx), hilbertifyVecField,
      H10Function.zeroExtensionGrad_apply_of_mem _ hx]
  · by_cases hx' : x ∈ V
    · simp [Set.indicator_of_mem hx', Set.indicator_of_notMem hx,
        H10Function.zeroExtensionGrad_apply_of_not_mem _ hx, hilbertifyVecField]
    · simp only [Set.indicator_of_notMem hx', Set.indicator_of_notMem hx]

/-- The Dirichlet gradient subspaces increase with the domain. -/
theorem dirichletGradientSpace_mono {d : ℕ} {U V : Set (Vec d)}
    (hU : IsOpen U) (hV : IsOpen V) (hUV : U ⊆ V) :
    dirichletGradientSpace U hU ≤ dirichletGradientSpace V hV := by
  apply Submodule.topologicalClosure_mono
  apply Submodule.span_mono
  rintro _ ⟨u, rfl⟩
  exact ⟨u.extendByZeroToOpenSuperset hU.measurableSet hV hUV,
    dirichletGradient_extend hU hV hUV u⟩

private theorem inner_dirichletGradient {d : ℕ} {U : Set (Vec d)} (hU : MeasurableSet U)
    (v : SpatialVectorL2 d) (u : H10Function U) :
    ⟪v, dirichletGradient hU u⟫_ℝ =
      ∫ x in U, vecDot (fun i => v x i) (u.toH1Function.grad x) ∂volume := by
  rw [L2.inner_def]
  have hfun : (fun x => ⟪v x, dirichletGradient hU u x⟫_ℝ) =ᵐ[volume]
      U.indicator (fun x => vecDot (fun i => v x i) (u.toH1Function.grad x)) := by
    filter_upwards [coe_dirichletGradient hU u] with x hx
    rw [hx]
    by_cases h : x ∈ U
    · simp only [Set.indicator_of_mem h, HilbertVec.inner_def]
      rfl
    · simp only [Set.indicator_of_notMem h, inner_zero_right]
  rw [integral_congr_ae hfun, integral_indicator hU]

private theorem projection_matVecMul_one {d : ℕ} (a : Vec d) :
    matVecMul (1 : Mat d) a = a := by
  funext i
  simp [matVecMul, Matrix.one_apply, Finset.sum_ite_eq]

/-- The cube projection is the zero-extended solution gradient of the
identity-coefficient Dirichlet problem with load `f` in the divergence
convention of `IsZeroTraceDirichletRhsWeakSolution`. -/
theorem exists_dirichletGradient_eq_cubeProjection {d : ℕ} [NeZero d]
    (Q : TriadicCube d) (f : SpatialVectorL2 d) :
    ∃ u : H10Function (openCubeSet Q),
      IsZeroTraceDirichletRhsWeakSolution
        (fun _ : Vec d => (1 : Matrix (Fin d) (Fin d) ℝ)) (openCubeSet Q) u
        (fun x i => f x i) ∧
      dirichletGradient (measurableSet_openCubeSet Q) u =
        ((dirichletGradientSpace (openCubeSet Q) (isOpen_openCubeSet Q) :
          Submodule ℝ (SpatialVectorL2 d))).starProjection f := by
  let U := openCubeSet Q
  have hU : IsOpen U := isOpen_openCubeSet Q
  let F : Vec d → Vec d := fun x i => f x i
  have hF : MemVectorL2 U F :=
    ((HilbertVec.continuousLinearEquivVec d).toContinuousLinearMap.comp_memLp'
      (Lp.memLp f)).restrict U
  obtain ⟨u, hu, _⟩ := CubeCalderonZygmund.exists_openCubeSetScalarDivergenceSolution
    Q (show (0 : ℝ) < 1 by exact zero_lt_one) (-F) hF.neg
  have hw : IsZeroTraceDirichletRhsWeakSolution
      (fun _ : Vec d => (1 : Matrix (Fin d) (Fin d) ℝ)) U u F := by
    intro ψ
    simpa only [one_mul, projection_matVecMul_one, Pi.neg_apply, vecDot_neg_left,
      integral_neg, neg_neg] using hu ψ
  refine ⟨u, hw, (Submodule.eq_starProjection_of_mem_orthogonal ?_ ?_).symm⟩
  · exact Submodule.le_topologicalClosure _ (Submodule.subset_span (Set.mem_range_self u))
  · change f - dirichletGradient hU.measurableSet u ∈
      (Submodule.span ℝ (Set.range (dirichletGradient hU.measurableSet))).topologicalClosureᗮ
    rw [Submodule.orthogonal_closure, Submodule.mem_orthogonal']
    intro w hw'
    change w ∈ Submodule.span ℝ (Set.range (dirichletGradient hU.measurableSet)) at hw'
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hw'
    · rintro _ ⟨ψ, rfl⟩
      rw [inner_sub_left, inner_dirichletGradient, inner_dirichletGradient]
      have hae : (fun x => vecDot (fun i => dirichletGradient hU.measurableSet u x i)
          (ψ.toH1Function.grad x)) =ᵐ[volume.restrict U]
          fun x => vecDot (u.toH1Function.grad x) (ψ.toH1Function.grad x) := by
        filter_upwards [ae_restrict_of_ae (coe_dirichletGradient hU.measurableSet u),
          ae_restrict_mem hU.measurableSet] with x hx hxU
        rw [hx, Set.indicator_of_mem hxU]
        rfl
      rw [integral_congr_ae hae]
      exact sub_eq_zero.mpr (by simpa only [projection_matVecMul_one] using (hw ψ).symm)
    · exact inner_zero_right _
    · intro a b _ _ ha hb
      rw [inner_add_right, ha, hb, add_zero]
    · intro c a _ ha
      rw [inner_smul_right, ha, mul_zero]

end

end SpontaneousStochasticity.EuclideanProjection
