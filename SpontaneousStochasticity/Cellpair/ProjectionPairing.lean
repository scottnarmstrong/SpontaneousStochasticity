module

public import SpontaneousStochasticity.Cellpair.Projection
public import Homogenization.Sobolev.L2Ambient
import Homogenization.Besov.Duality.ProjectedPairing.Averages
import Homogenization.Sobolev.Foundations.CubePoisson.Solver

/-! # Orthogonality of projected fields and projection residuals -/

public section

namespace SpontaneousStochasticity.Cellpair

open Homogenization MeasureTheory
open scoped ENNReal

/-- The triadic projection is in vector (L²) for the open cube measure. -/
theorem memVectorL2_cellpair_projection {d : ℕ} (Q : Homogenization.TriadicCube d)
    (n : ℕ) (F : Vec d → Vec d) : MemVectorL2 (openCubeSet Q) (cubeProjectionVec Q n F) :=
  MemLp.of_eval fun i => memL2On_openCubeSet_of_memLp_normalizedCubeMeasure Q
    (cubeProjection_memLp Q n 2 fun x => F x i)

private theorem cellpair_scalar_projection_orthogonal {d : ℕ}
    (Q : Homogenization.TriadicCube d) (n : ℕ) (f g : Vec d → ℝ)
    (hf : MemScalarL2 (openCubeSet Q) f) :
    (∫ x in openCubeSet Q, cubeProjection Q n g x * (f x - cubeProjection Q n f x)) = 0 := by
  let ψ (x : Vec d) := cubeProjection Q n g x * (f x - cubeProjection Q n f x)
  have hfn := memL2On_openCubeSet_normalizedCubeMeasure hf
  have hi : IntegrableOn ψ (cubeSet Q) volume :=
    integrableOn_of_integrable_normalizedCubeMeasure (Q := Q)
      ((cubeProjection_memLp Q n 2 g).integrable_mul
        (hfn.sub (cubeProjection_memLp Q n 2 f)))
  have he : cubeAverage Q ψ = 0 := by
    rw [cubeAverage_eq_descendantsAverage_cubeAverage_of_integrableOn Q n ψ hi]
    dsimp only [descendantsAverage]
    suffices (∑ R ∈ descendantsAtDepth Q n, cubeAverage R ψ) = 0 by rw [this, mul_zero]
    apply Finset.sum_eq_zero
    intro R hR
    have hfr := memLp_on_descendant_of_memLp hR hfn
    let : IsProbabilityMeasure (normalizedCubeMeasure R) :=
      ⟨normalizedCubeMeasure_apply_univ R⟩
    exact cubeAverage_mul_cubeProjection_cubeProjectionResidual_eq_zero_of_mem_descendantsAtDepth
      2 f g hR (hfr.sub (memLp_const (cubeAverage R f))) (by norm_num)
  change (cubeVolume Q)⁻¹ * (∫ x in cubeSet Q, ψ x) = 0 at he
  rw [setIntegral_cubeSet_eq_setIntegral_openCubeSet] at he
  exact (mul_eq_zero.mp he).resolve_left (inv_ne_zero (cubeVolume_pos Q).ne')

/-- Pairing with a projected vector field kills the residual at that depth. -/
theorem integral_cellpair_projection_residual_eq_zero {d : ℕ}
    (Q : Homogenization.TriadicCube d) (n : ℕ) (F G : Vec d → Vec d)
    (hG : MemVectorL2 (openCubeSet Q) G) :
    (∫ x in openCubeSet Q, vecDot (cubeProjectionVec Q n F x)
      (G x - cubeProjectionVec Q n G x)) = 0 := by
  have hF := memVectorL2_cellpair_projection Q n F
  have hGp := memVectorL2_cellpair_projection Q n G
  unfold vecDot
  rw [integral_finsetSum Finset.univ (f := fun i x => cubeProjectionVec Q n F x i *
    (G x - cubeProjectionVec Q n G x) i) (fun i _ =>
      (hF.eval i).integrable_mul ((hG.sub hGp).eval i))]
  simp only [Pi.sub_apply, cubeProjectionVec_apply]
  exact Finset.sum_eq_zero fun i _ =>
    cellpair_scalar_projection_orthogonal Q n (fun x => G x i) (fun x => F x i) (hG.eval i)

/-- The (L²) pairing at the finer depth can use the coarse projection
residual in place of the increment. -/
theorem integral_cellpair_projection_increment_eq_residual {d : ℕ}
    (Q : Homogenization.TriadicCube d) (n : ℕ) (F G : Vec d → Vec d)
    (hG : MemVectorL2 (openCubeSet Q) G) :
    (∫ x in openCubeSet Q, vecDot (cubeProjectionVec Q (n + 1) F x)
      (cubeProjectionVec Q (n + 1) G x - cubeProjectionVec Q n G x)) =
    ∫ x in openCubeSet Q, vecDot (cubeProjectionVec Q (n + 1) F x)
      (G x - cubeProjectionVec Q n G x) := by
  let A := cubeProjectionVec Q (n + 1) F
  let B := cubeProjectionVec Q (n + 1) G
  let C := cubeProjectionVec Q n G
  have hA := memVectorL2_cellpair_projection Q (n + 1) F
  have hB := memVectorL2_cellpair_projection Q (n + 1) G
  have hC := memVectorL2_cellpair_projection Q n G
  have hI : (∫ x in openCubeSet Q, vecDot (A x) (G x - B x)) = 0 :=
    integral_cellpair_projection_residual_eq_zero Q (n + 1) F G hG
  change _ = ∫ x in openCubeSet Q, vecDot (A x) (G x - C x)
  have heq (x : Vec d) : vecDot (A x) (G x - C x) =
      vecDot (A x) (G x - B x) + vecDot (A x) (B x - C x) := by
    rw [← vecDot_add_right, sub_add_sub_cancel]
  simp_rw [heq]
  rw [integral_add (f := fun x => vecDot (A x) (G x - B x))
    (g := fun x => vecDot (A x) (B x - C x)) (integrableOn_vecDot_of_memVectorL2 hA (hG.sub hB))
    (integrableOn_vecDot_of_memVectorL2 hA (hB.sub hC)), hI, zero_add]

/-- The usual unnormalized Euclidean (L²) norm expressed as a squared integral. -/
theorem cellpair_vector_L2_sq_eq {d : ℕ} {U : Set (Vec d)} {f : Vec d → Vec d}
    (hf : MemVectorL2 U f) :
    ‖toHilbertVectorL2OfVecField hf‖ ^ 2 = ∫ x in U, ‖HilbertVec.ofVec (f x)‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_toHilbertVectorL2OfVecField_eq_integral]
  apply integral_congr_ae
  filter_upwards with x
  exact HilbertVec.norm_sq_eq_vecDot (HilbertVec.ofVec (f x)) |>.symm

/-- The Cauchy–Schwarz bound for the unnormalized vector pairing on a cell. -/
theorem abs_integral_cellpair_vecDot_le {d : ℕ} {U : Set (Vec d)} {f g : Vec d → Vec d}
    (hf : MemVectorL2 U f) (hg : MemVectorL2 U g) :
    |∫ x in U, vecDot (f x) (g x)| ≤
      ‖toHilbertVectorL2OfVecField hf‖ * ‖toHilbertVectorL2OfVecField hg‖ := by
  rw [← inner_toHilbertVectorL2OfVecField_eq_integral hf hg]
  exact abs_real_inner_le_norm _ _

end SpontaneousStochasticity.Cellpair
