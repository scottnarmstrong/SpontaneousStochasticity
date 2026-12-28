module

public import Homogenization.Sobolev.H1.Definitions
public import Homogenization.Geometry.CubeMetric
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import SpontaneousStochasticity.Cellpair.SmoothCubePoincare
import SpontaneousStochasticity.Trace.Density
import SpontaneousStochasticity.Ergodic.Triadic
import Homogenization.Sobolev.Foundations.CubeNeumannW22CZ.WeakInteriorDQ.SmoothLimit
import Homogenization.Sobolev.Foundations.H1Graph.Graph

/-! # The sharp cell Poincaré estimate for weak gradients -/

public section

namespace SpontaneousStochasticity.Cellpair

open Homogenization MeasureTheory Filter
open scoped ENNReal Topology

private theorem cellpair_int_sq_eq_scalarL2_sq {d : ℕ} {U : Set (Vec d)}
    {f : Vec d → ℝ} (hf : MemScalarL2 U f) :
    (∫ x in U, f x ^ 2) = ‖toScalarL2 hf‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_toScalarL2_eq_integral_mul]
  simp only [pow_two]

private theorem cubeAverage_eq_cellpair_integralAverage {d : ℕ}
    (Q : Homogenization.TriadicCube d) (f : Vec d → ℝ) :
    cubeAverage Q f = integralAverage (openCubeSet Q) f := by
  unfold cubeAverage integralAverage
  rw [volume_openCubeSet_toReal, setIntegral_cubeSet_eq_setIntegral_openCubeSet]

private theorem cellpair_smooth_openCube_poincare_sq {d : ℕ}
    (Q : Homogenization.TriadicCube d) {f : Vec d → ℝ} (hf : ContDiff ℝ 1 f) :
    (∫ x in openCubeSet Q, (f x - integralAverage (openCubeSet Q) f) ^ 2) ≤
      (d : ℝ) * (cubeScaleFactor Q / Real.pi) ^ 2 *
        ∑ i : Fin d, ∫ x in openCubeSet Q, (fderiv ℝ f x (basisVec i)) ^ 2 := by
  have h := cellpair_smooth_cube_poincare_sq Q hf
  have ha (g : Vec d → ℝ) : ∫ x, g x ∂normalizedCubeMeasure Q =
      (cubeVolume Q)⁻¹ * ∫ x in openCubeSet Q, g x := by
    rw [← cubeAverage_eq_integral_normalizedCubeMeasure, cubeAverage,
      setIntegral_cubeSet_eq_setIntegral_openCubeSet]
  simp_rw [cubeAverage_eq_cellpair_integralAverage Q, ha, ← Finset.mul_sum] at h
  rw [mul_left_comm ((d : ℝ) * (cubeScaleFactor Q / Real.pi) ^ 2)] at h
  exact (mul_le_mul_iff_right₀ (inv_pos.mpr (cubeVolume_pos Q))).mp h

/-- The squared Poincaré inequality on a triadic cube, with unnormalized
Lebesgue measure and the paper's factor `d (r/π)²`. -/
theorem cellpair_cube_poincare_sq {d : ℕ} (Q : Homogenization.TriadicCube d)
    (u : H1Function (openCubeSet Q)) :
    (∫ x in openCubeSet Q, (u.toFun x - cubeAverage Q u.toFun) ^ 2) ≤
      (d : ℝ) * (cubeScaleFactor Q / Real.pi) ^ 2 *
        ∑ i : Fin d, ∫ x in openCubeSet Q, (u.grad x i) ^ 2 := by
  let U := openCubeSet Q
  have hU := isOpenBoundedConvexDomain_openCubeSet Q
  have hpos : 0 < cubeScaleFactor Q := zpow_pos (by norm_num : (0 : ℝ) < 3) _
  have hdomain : U = openCube (triadicCubeShift Q) (cubeScaleFactor Q) :=
    Ergodic.triadic_openCubeSet_eq_openCube Q
  have happrox (V : Set (Vec d))
      (hV : V = openCube (triadicCubeShift Q) (cubeScaleFactor Q)) (w : H1Function V) :
      ∃ f : ℕ → Vec d → ℝ,
        (∀ n, ContDiff ℝ (⊤ : ℕ∞) (f n)) ∧
        Tendsto (fun n => eLpNorm (fun x => f n x - w.toFun x) 2 (volumeMeasureOn V))
          atTop (nhds 0) ∧
        ∀ i : Fin d, Tendsto (fun n => eLpNorm
          (fun x => fderiv ℝ (f n) x (basisVec i) - w.grad x i) 2 (volumeMeasureOn V))
          atTop (nhds 0) := by
    subst V
    exact Trace.exists_trace_openCube_smooth_approx hpos w
  obtain ⟨f, hf, hval, hgrad⟩ := happrox U hdomain u
  let fv (n : ℕ) := H1Function.ofContDiffOnIsOpenBoundedConvexDomain hU
    ((hf n).of_le (by simp))
  let : IsFiniteMeasure (volumeMeasureOn U) := hU.isFiniteMeasure_restrict_volume
  have hval' : Tendsto (fun n => (fv n).toScalarL2) atTop (nhds u.toScalarL2) :=
    tendsto_toScalarL2_of_tendsto_eLpNorm (fun n => (fv n).memL2) u.memL2 hval
  have hg (i : Fin d) : Tendsto (fun n => (fv n).gradCoordToScalarL2 i) atTop
      (nhds (u.gradCoordToScalarL2 i)) :=
    tendsto_toScalarL2_of_tendsto_eLpNorm (fun n => (fv n).gradMemL2 i) (u.gradMemL2 i) (hgrad i)
  have hl := (H1Function.tendsto_toScalarL2_subAverage_of_tendsto_toScalarL2 hval').norm.pow 2
  have hr := tendsto_finsetSum Finset.univ (fun i (_ : i ∈ Finset.univ) => (hg i).norm.pow 2)
  have hb (n : ℕ) : ‖(fv n).subAverage.toScalarL2‖ ^ 2 ≤
      ((d : ℝ) * (cubeScaleFactor Q / Real.pi) ^ 2) *
        ∑ i : Fin d, ‖(fv n).gradCoordToScalarL2 i‖ ^ 2 := by
    simp only [H1Function.toScalarL2, H1Function.gradCoordToScalarL2,
      ← cellpair_int_sq_eq_scalarL2_sq, H1Function.subAverage_apply]
    exact cellpair_smooth_openCube_poincare_sq Q ((hf n).of_le (by simp))
  have h := le_of_tendsto_of_tendsto' hl (hr.const_mul _) hb
  simpa only [H1Function.toScalarL2, H1Function.gradCoordToScalarL2,
    ← cellpair_int_sq_eq_scalarL2_sq, H1Function.subAverage_apply,
    cubeAverage_eq_cellpair_integralAverage] using h

end SpontaneousStochasticity.Cellpair
