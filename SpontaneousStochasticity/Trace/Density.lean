module

public import SpontaneousStochasticity.Statements.Defs.OpenCube
public import Homogenization.Sobolev.H1.Definitions
public import Homogenization.Sobolev.Foundations.AxisCube
import Homogenization.Sobolev.Foundations.PoincareW1p.ConvexApproxTendsto
import Homogenization.Sobolev.W1p.FiniteMeasureDowngrade
import Homogenization.Sobolev.Truncation.Basic
import SpontaneousStochasticity.Classical.CubeGeometry

/-!
# Smooth approximation on cubes

Ambient smooth density follows by inward dilation and mollification.
Compactly supported Sobolev tests use the zero-trace approximation on a cube
containing the support.
-/

public section

namespace SpontaneousStochasticity.Trace

open Homogenization MeasureTheory Filter
open scoped ENNReal Topology

variable {d : ℕ}

/-- The cube carrier satisfies the domain hypotheses for convex approximation. -/
theorem trace_openCube_domain (z : Vec d) (r : ℝ) :
    IsOpenBoundedConvexDomain (openCube z r) := by
  convert isOpenBoundedConvexDomain_axisCube (fun i => z i - r / 2) r using 1
  unfold openCube axisCube
  congr 1
  funext i
  congr 1
  ring

/-- Smooth ambient functions approximate both the values and the weak
gradient of an `H¹` function on a positive-side cube. -/
theorem exists_trace_openCube_smooth_approx {z : Vec d} {r : ℝ} (hr : 0 < r)
    (u : H1Function (openCube z r)) :
    ∃ f : ℕ → Vec d → ℝ,
      (∀ n, ContDiff ℝ (⊤ : ℕ∞) (f n)) ∧
      Tendsto (fun n => eLpNorm (fun x => f n x - u.toFun x) 2
        (volume.restrict (openCube z r))) atTop (nhds 0) ∧
      ∀ i : Fin d, Tendsto (fun n => eLpNorm
        (fun x => fderiv ℝ (f n) x (basisVec i) - u.grad x i) 2
        (volume.restrict (openCube z r))) atTop (nhds 0) := by
  have hQ := trace_openCube_domain z r
  let : IsFiniteMeasure (volume.restrict (openCube z r)) :=
    hQ.isFiniteMeasure_restrict_volume
  let w := u.toW1pOfExponentLETwo FiniteLpExponent.two (by rfl)
  have hpos : 0 < r / 4 := by positivity
  have hball : Metric.closedBall z (r / 4) ⊆ openCube z r := by
    rw [SpontaneousStochasticity.Classical.openCube_eq_supBall z hr]
    exact Metric.closedBall_subset_ball (by linarith only [hr])
  let f (n : ℕ) := W1pFunction.convexApproxSmoothW1p hQ
    (by norm_num : (1 : ℝ≥0∞) ≤ 2) w z hpos n
  have hs (n : ℕ) : ContDiff ℝ (⊤ : ℕ∞) (f n).toFun := by
    exact contDiff_convexApproxSmoothRepresentative hQ.isOpen.measurableSet
      (isConvexApproxKernel_unitConvexApproxKernel (d := d)) (by norm_num)
      w.memLp hpos (W1pFunction.unitConvexApproxScale_pos n)
  refine ⟨fun n => (f n).toFun, hs, ?_, ?_⟩
  · exact w.tendsto_convexApproxSmoothW1p_toFun_eLpNorm_sub hQ
      (by norm_num) (by norm_num) hball hpos
  · intro i
    exact w.tendsto_convexApproxSmoothW1p_grad_eLpNorm_sub hQ
      (by norm_num) (by norm_num) hball hpos i

/-- A Sobolev test supported in a compact subset of a cube has smooth
approximants supported in that cube. For a whole-space test one first restricts
to any cube containing its support. -/
theorem trace_openCube_memH10_of_compactSupport {z : Vec d} {r : ℝ}
    (u : H1Function (openCube z r)) {K : Set (Vec d)} (hK : IsCompact K)
    (hKQ : K ⊆ openCube z r) (hu : ∀ x, x ∉ K → u.toFun x = 0) :
    MemH10 (openCube z r) u.toFun :=
  memH10_of_compactSupport (trace_openCube_domain z r) u hK hKQ hu

end SpontaneousStochasticity.Trace
