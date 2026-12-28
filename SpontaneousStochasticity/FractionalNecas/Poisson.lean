module

public import Homogenization.Sobolev.Foundations.CubeDirichletH2.Regularity
import Homogenization.Sobolev.Foundations.H10Graph
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.Normed.Operator.Banach

/-!
# Scalar Dirichlet Poisson tests on cubes

The closed zero-trace graph provides the weak Poisson test for an arbitrary
scalar square-integrable load.
-/

public section

namespace SpontaneousStochasticity.FractionalNecas

open Homogenization MeasureTheory

/-- Solve the scalar Poisson equation using the coercive gradient pairing on
the closed zero-trace graph. -/
theorem exists_cube_dirichlet_poisson {d : ℕ} [NeZero d] (Q : TriadicCube d)
    {f : Vec d → ℝ} (hf : MemScalarL2 (openCubeSet Q) f) :
    ∃ w : H10Function (openCubeSet Q), CubeDirichletWeakPoissonProblem Q w f := by
  let U := openCubeSet Q
  have hU : IsOpenBoundedConvexDomain U := isOpenBoundedConvexDomain_openCubeSet Q
  let X := H10GraphClosedSpace (d := d) U
  let D : X →L[ℝ] HilbertVectorL2 U := H10GraphClosed.gradientCLM
  let V : X →L[ℝ] ScalarL2 U := H10GraphClosed.valueCLM
  obtain ⟨K, hK⟩ := H10GraphClosed.exists_antilipschitzWith_gradientCLM hU
  have hclosed : IsClosed (Set.range D) := hK.isClosed_range D.uniformContinuous
  let e : X ≃L[ℝ] D.range := D.equivRange hK.injective hclosed
  let : CompleteSpace D.range := hclosed.completeSpace_coe
  let L : D.range →L[ℝ] ℝ :=
    (innerSL ℝ (toScalarL2 hf)).comp (V.comp e.symm.toContinuousLinearMap)
  let g : D.range := (InnerProductSpace.toDual ℝ D.range).symm L
  let wGraph : X := e.symm g
  have heq (x : X) : inner ℝ (D wGraph) (D x) = inner ℝ (toScalarL2 hf) (V x) := by
    change inner ℝ ((e wGraph : D.range) : HilbertVectorL2 U)
      ((e x : D.range) : HilbertVectorL2 U) = _
    rw [show e wGraph = g from e.apply_symm_apply g]
    change inner ℝ g (e x) = _
    rw [show inner ℝ g (e x) = L (e x) from InnerProductSpace.toDual_symm_apply]
    change inner ℝ (toScalarL2 hf) (V (e.symm (e x))) = _
    rw [e.symm_apply_apply]
  obtain ⟨w, _, hw⟩ := exists_h10Function_of_mem_h10GraphClosedSubmodule hU wGraph.property
  refine ⟨w, fun φ => ?_⟩
  let φGraph : X := ⟨(φ.toH1Function.toScalarL2, φ.toH1Function.gradToHilbertVectorL2),
    (h10GraphSubmodule U).le_topologicalClosure (h10_pair_mem_h10GraphSubmodule φ)⟩
  have h := heq φGraph
  change inner ℝ wGraph.val.2 φ.toH1Function.gradToHilbertVectorL2 =
    inner ℝ (toScalarL2 hf) φ.toH1Function.toScalarL2 at h
  rw [← hw] at h
  exact (inner_toHilbertVectorL2OfVecField_eq_integral
      w.toH1Function.grad_memVectorL2 φ.toH1Function.grad_memVectorL2).symm.trans
    (h.trans (inner_toScalarL2_eq_integral_mul hf φ.toH1Function.memL2))

end SpontaneousStochasticity.FractionalNecas
