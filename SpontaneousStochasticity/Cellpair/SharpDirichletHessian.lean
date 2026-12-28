module

public import Homogenization.Sobolev.Foundations.CubeDirichletH2.Definitions
import Homogenization.Sobolev.Foundations.CubeDirichletH2.Regularity
import SpontaneousStochasticity.Cellpair.HessianStability
import SpontaneousStochasticity.Cellpair.SmoothCubeHessian
import SpontaneousStochasticity.Cellpair.SmoothDirichletPoisson
import SpontaneousStochasticity.Cellpair.SmoothForcingApproximation

/-! # The constant-one Dirichlet Hessian readout on a cube -/

public section

namespace SpontaneousStochasticity.Cellpair

open Homogenization MeasureTheory Filter CubeDirichletWeakPoissonProblem
open scoped ENNReal Topology

private theorem cellpair_scalar_norm_sq_eq {d : ℕ} {U : Set (Vec d)}
    {f : Vec d → ℝ} (hf : MemScalarL2 U f) :
    ‖toScalarL2 hf‖ ^ 2 = ∫ x in U, f x ^ 2 := by
  rw [toScalarL2, Lp.norm_toLp]
  exact toReal_eLpNorm_two_sq_eq_integral_sq hf

private theorem cellpair_integral_normalized_eq_scale {d : ℕ}
    (Q : Homogenization.TriadicCube d) (f : Vec d → ℝ) :
    (∫ x, f x ∂normalizedCubeMeasure Q) = (cubeVolume Q)⁻¹ * ∫ x in openCubeSet Q, f x := by
  rw [normalizedCubeMeasure, cubeMeasure, volume_restrict_cubeSet_eq_volume_restrict_openCubeSet,
    integral_smul_measure, ENNReal.toReal_ofReal (inv_nonneg.mpr (cubeVolume_pos Q).le), smul_eq_mul]

private theorem cellpair_norm_sq_smooth_hessian_eq {d : ℕ} (Q : Homogenization.TriadicCube d)
    {f : Vec d → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f)
    (hl : ∀ i x, x i = cubeCenter Q i - cubeRadius Q → f x = 0)
    (hr : ∀ i x, x i = cubeCenter Q i + cubeRadius Q → f x = 0)
    (u : H10Function (openCubeSet Q)) (H : HasWeakHessianOn (openCubeSet Q) u.toH1Function)
    (hH : ∀ i j, H.hess i j = euclideanCoordSecondDeriv i j f)
    (hfL : MemScalarL2 (openCubeSet Q) (fun x => -euclideanCoordLaplacian f x)) :
    (∑ i : Fin d, ∑ j : Fin d, ‖H.hessCoordToScalarL2 i j‖ ^ 2) = ‖toScalarL2 hfL‖ ^ 2 := by
  have he := integral_cellpair_smooth_hessian_sq_eq_laplacian_sq Q hf hl hr
  simp_rw [cellpair_integral_normalized_eq_scale, ← Finset.mul_sum] at he
  simp_rw [HasWeakHessianOn.hessCoordToScalarL2, cellpair_scalar_norm_sq_eq, hH, neg_sq]
  exact mul_left_cancel₀ (inv_ne_zero (cubeVolume_pos Q).ne') he

/-- For a weak Dirichlet solution of (-Delta u=f), the unnormalized squared
Frobenius Hessian norm equals the unnormalized squared (L²) norm of (f). -/
theorem exists_cellpair_dirichlet_hessian_sq_eq {d : ℕ} [NeZero d]
    (Q : Homogenization.TriadicCube d) {f : Vec d → ℝ}
    (hf : MemScalarL2 (openCubeSet Q) f) (u : H10Function (openCubeSet Q))
    (hu : CubeDirichletWeakPoissonProblem Q u f) :
    ∃ H : HasWeakHessianOn (openCubeSet Q) u.toH1Function,
      (∑ i : Fin d, ∑ j : Fin d, ∫ x in openCubeSet Q, (H.hess i j x) ^ 2) =
        ∫ x in openCubeSet Q, (f x) ^ 2 := by
  obtain ⟨H, _⟩ := (CubeDirichletWeakPoissonProblem.cubeDirichletH2RegularityVolumeL2Exact Q).2
    u f (memL2On_openCubeSet_normalizedCubeMeasure hf) hu
  refine ⟨H, ?_⟩
  let U := openCubeSet Q
  obtain ⟨Fₙ, w, hFₙ, hw⟩ := exists_cellpair_smooth_forcing_approximation Q (toScalarL2 hf)
  let g (n : ℕ) (x : Vec d) := -euclideanCoordLaplacian (w n) x
  have hg (n : ℕ) : MemScalarL2 U (g n) :=
    memL2On_cellpair_of_continuous Q (contDiff_euclideanCoordLaplacian (hw n).1).continuous.neg
  have hFg (n : ℕ) : toScalarL2 (hg n) = Fₙ n :=
    Lp.ext ((coeFn_toScalarL2 (hg n)).trans (hw n).2.2.2.symm)
  choose v G hweak hG using fun n =>
    exists_cellpair_smooth_dirichlet_poisson Q (hw n).1 (hw n).2.1 (hw n).2.2.1
  have hconv (i j : Fin d) : Tendsto (fun n => (G n).hessCoordToScalarL2 i j)
      atTop (𝓝 (H.hessCoordToScalarL2 i j)) := by
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    have hlim := (tendsto_iff_norm_sub_tendsto_zero.mp hFₙ).const_mul
      (cubeDirichletH2RegularityVolumeL2ConstantExact d)
    rw [mul_zero] at hlim
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
      (fun _ => norm_nonneg _) (fun n => ?_)
    rw [← hFg n]
    exact norm_cellpair_hessian_sub_le Q (hg n) hf (hweak n) hu (G n) H i j
  have hE (n : ℕ) :
      (∑ i : Fin d, ∑ j : Fin d, ‖(G n).hessCoordToScalarL2 i j‖ ^ 2) = ‖Fₙ n‖ ^ 2 := by
    rw [← hFg n]
    exact cellpair_norm_sq_smooth_hessian_eq Q (hw n).1 (hw n).2.1 (hw n).2.2.1
      (v n) (G n) (hG n) (hg n)
  have hlim := tendsto_finsetSum Finset.univ (fun i (_ : i ∈ Finset.univ) =>
    tendsto_finsetSum Finset.univ (fun j (_ : j ∈ Finset.univ) => (hconv i j).norm.pow 2))
  have hid := tendsto_nhds_unique (hlim.congr hE) (hFₙ.norm.pow 2)
  simpa only [HasWeakHessianOn.hessCoordToScalarL2, cellpair_scalar_norm_sq_eq] using hid

end SpontaneousStochasticity.Cellpair
