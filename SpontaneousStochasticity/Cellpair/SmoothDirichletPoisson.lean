module

public import Homogenization.Sobolev.Foundations.CubeDirichletH2.Definitions
public import Homogenization.Sobolev.Foundations.EuclideanL2CZ
import Homogenization.Sobolev.Foundations.CubeNeumannW22CZ.WeakInteriorDQ.FaceVanishCollar
import Homogenization.Sobolev.Foundations.CubeNeumannW22CZ.WeakInteriorDQ.SmoothLimit

/-! # Weak Poisson and Hessian readouts for smooth Dirichlet functions -/

public section

namespace SpontaneousStochasticity.Cellpair

open Homogenization MeasureTheory Filter
open scoped ENNReal Topology

/-- Continuity on ambient space gives square integrability on a bounded cell. -/
theorem memL2On_cellpair_of_continuous {d : ℕ} (Q : Homogenization.TriadicCube d)
    {f : Vec d → ℝ} (hf : Continuous f) : MemScalarL2 (openCubeSet Q) f := by
  let μ := volumeMeasureOn (openCubeSet Q)
  let : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr (volume_openCubeSet_lt_top Q).ne
  have hK := isCompact_closedBall (cubeCenter Q) (cubeRadius Q)
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hf.continuousOn
  apply MemLp.of_bound (μ := μ) hf.aestronglyMeasurable C
  filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_openCubeSet Q)] with x hx
  exact hC x (cubeSet_subset_closedBall Q (openCubeSet_subset_cubeSet Q hx))

/-- A smooth function vanishing on the faces defines a weak Dirichlet solution
with its classical negative Laplacian and classical Hessian on the cube. -/
theorem exists_cellpair_smooth_dirichlet_poisson {d : ℕ} (Q : Homogenization.TriadicCube d)
    {f : Vec d → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f)
    (hl : ∀ i x, x i = cubeCenter Q i - cubeRadius Q → f x = 0)
    (hr : ∀ i x, x i = cubeCenter Q i + cubeRadius Q → f x = 0) :
    ∃ (u : H10Function (openCubeSet Q))
      (H : HasWeakHessianOn (openCubeSet Q) u.toH1Function),
      CubeDirichletWeakPoissonProblem Q u (fun x => -euclideanCoordLaplacian f x) ∧
        ∀ i j, H.hess i j = euclideanCoordSecondDeriv i j f := by
  let U := openCubeSet Q
  have hL (i : Fin d) (x : Vec d) : f (cubeLowerFaceProjection Q i x) = 0 := by
    apply hl i
    simp [cubeLowerFaceProjection, cubeLowerFaceCoord_eq_cubeCenter_sub_cubeRadius]
  have hR (i : Fin d) (x : Vec d) : f (cubeUpperFaceProjection Q i x) = 0 := by
    apply hr i
    simp [cubeUpperFaceProjection, cubeUpperFaceCoord_eq_cubeCenter_add_cubeRadius]
  let u := H10Function.ofContDiffFaceZeroOnOpenCubeSetNoCompact Q hf hL hR
  have hu := H10Function.ofContDiffFaceZeroOnOpenCubeSetNoCompact_toFun_ae Q hf hL hR
  have hm (i : Fin d) : MemScalarL2 U (euclideanCoordDeriv i f) :=
    memL2On_cellpair_of_continuous Q (contDiff_euclideanCoordDeriv hf i).continuous
  have hm₂ (i j : Fin d) : MemScalarL2 U (euclideanCoordSecondDeriv i j f) :=
    memL2On_cellpair_of_continuous Q (contDiff_euclideanCoordSecondDeriv hf i j).continuous
  have hcl (i : Fin d) : HasWeakPartialDerivOn U i f (euclideanCoordDeriv i f) :=
    HasWeakPartialDerivOn.of_contDiff (hf.of_le (by simp))
  have hg (i : Fin d) : (fun x => u.toH1Function.grad x i) =ᵐ[volumeMeasureOn U]
      euclideanCoordDeriv i f := by
    refine HasWeakPartialDerivOn.ae_eq (isOpen_openCubeSet Q)
      (locallyIntegrableOn_of_locallyIntegrable_restrict
        ((u.toH1Function.gradMemL2 i).locallyIntegrable (by norm_num)))
      (locallyIntegrableOn_of_locallyIntegrable_restrict ((hm i).locallyIntegrable (by norm_num)))
      (u.toH1Function.hasWeakGradient i) ?_
    intro φ hφ hc hs
    rw [integral_congr_ae (hu.mono fun x hx => by rw [hx])]
    exact hcl i φ hφ hc hs
  have hcl₂ (i j : Fin d) : HasWeakPartialDerivOn U j (euclideanCoordDeriv i f)
      (euclideanCoordSecondDeriv i j f) :=
    HasWeakPartialDerivOn.of_contDiff ((contDiff_euclideanCoordDeriv hf i).of_le (by simp))
  let H : HasWeakHessianOn U u.toH1Function :=
    { hess := fun i j => euclideanCoordSecondDeriv i j f
      hess_memL2 := hm₂
      weak_second := fun i j φ hφ hc hs => by
        rw [integral_congr_ae ((hg i).mono fun x hx => by rw [hx])]
        exact hcl₂ i j φ hφ hc hs }
  refine ⟨u, H, ?_, fun _ _ => rfl⟩
  intro φ
  have hpair (i : Fin d) :
      (∫ x in U, euclideanCoordDeriv i f x * φ.toH1Function.grad x i) =
      -(∫ x in U, euclideanCoordSecondDeriv i i f x * φ.toH1Function.toFun x) := by
    let φn (n : ℕ) := H10Function.ofContDiff (isOpen_openCubeSet Q) (φ.approx_smooth n)
      (φ.approx_hasCompactSupport n) (φ.approx_support_subset n)
    have h₁ := tendsto_integral_mul_of_tendsto_toScalarL2 (hm i)
      (fun n => (φn n).toH1Function.gradMemL2 i) (φ.toH1Function.gradMemL2 i)
      (tendsto_toScalarL2_of_tendsto_eLpNorm
        (fun n => (φn n).toH1Function.gradMemL2 i) (φ.toH1Function.gradMemL2 i)
        (φ.tendsto_approx_grad i))
    have h₂ := tendsto_integral_mul_of_tendsto_toScalarL2 (hm₂ i i)
      (fun n => (φn n).toH1Function.memL2) φ.toH1Function.memL2
      (tendsto_toScalarL2_of_tendsto_eLpNorm
        (fun n => (φn n).toH1Function.memL2) φ.toH1Function.memL2 φ.tendsto_approx)
    apply tendsto_nhds_unique h₁
    exact h₂.neg.congr fun n => (hcl₂ i i (φ.approx n) (φ.approx_smooth n)
      (φ.approx_hasCompactSupport n) (φ.approx_support_subset n)).symm
  change (∫ x in U, vecDot (u.toH1Function.grad x) (φ.toH1Function.grad x)) =
    ∫ x in U, -euclideanCoordLaplacian f x * φ.toH1Function.toFun x
  unfold vecDot euclideanCoordLaplacian
  simp only [← Finset.sum_neg_distrib, Finset.sum_mul, neg_mul]
  rw [integral_finsetSum Finset.univ (f := fun i x => u.toH1Function.grad x i * φ.toH1Function.grad x i)
    (fun i _ => (u.toH1Function.gradMemL2 i).integrable_mul (φ.toH1Function.gradMemL2 i)),
    integral_finsetSum Finset.univ (f := fun i x => -(euclideanCoordSecondDeriv i i f x *
      φ.toH1Function.toFun x)) (fun i _ => ((hm₂ i i).integrable_mul φ.toH1Function.memL2).neg)]
  apply Finset.sum_congr rfl
  intro i _
  rw [integral_neg, ← hpair i]
  exact integral_congr_ae ((hg i).mono fun x hx => congrArg (· * φ.toH1Function.grad x i) hx)

end SpontaneousStochasticity.Cellpair
