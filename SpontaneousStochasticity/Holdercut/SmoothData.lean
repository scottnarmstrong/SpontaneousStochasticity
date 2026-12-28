module

public import SpontaneousStochasticity.Statements.Defs.OpenCube
public import Homogenization.Sobolev.H1.Definitions
import SpontaneousStochasticity.Trace.Density
import Homogenization.Sobolev.H1.BasicLemmas

/-! # Smooth boundary data for the approximation in Appendix B -/

public section

namespace SpontaneousStochasticity.Holdercut

open Homogenization MeasureTheory Filter
open scoped ENNReal Topology

variable {d : ℕ}

/-- The smooth restriction sequence from dilation and mollification, with
convergence of both Sobolev components on the open cube. -/
theorem holdercut_smooth_data {y : Vec d} {r : ℝ} (hr : 0 < r)
    (u : H1Function (openCube y r)) :
    ∃ f : ℕ → H1Function (openCube y r),
      (∀ i, ContDiff ℝ (⊤ : ℕ∞) (f i).toFun) ∧
      Tendsto (fun i => eLpNorm (fun x => (f i).toFun x - u.toFun x) 2
        (volume.restrict (openCube y r))) atTop (𝓝 0) ∧
      ∀ j : Fin d, Tendsto (fun i => eLpNorm (fun x => (f i).grad x j - u.grad x j) 2
        (volume.restrict (openCube y r))) atTop (𝓝 0) := by
  obtain ⟨f, hs, hv, hg⟩ := Trace.exists_trace_openCube_smooth_approx hr u
  let F (i : ℕ) := H1Function.ofContDiffOnIsOpenBoundedConvexDomain
    (Trace.trace_openCube_domain y r) ((hs i).of_le (by simp))
  exact ⟨F, hs, hv, hg⟩

/-- Supported smooth density in the zero-trace branch. The boundary datum
of each approximant can be taken to be identically zero. -/
theorem holdercut_zero_trace_smooth_data {Q : Set (Vec d)}
    (u : H10Function Q) :
    ∃ f : ℕ → Vec d → ℝ,
      (∀ i, ContDiff ℝ (⊤ : ℕ∞) (f i)) ∧
      (∀ i, HasCompactSupport (f i)) ∧
      (∀ i, tsupport (f i) ⊆ Q) ∧
      Tendsto (fun i => eLpNorm (fun x => f i x - u.toH1Function.toFun x) 2
        (volume.restrict Q)) atTop (𝓝 0) ∧
      ∀ j : Fin d, Tendsto (fun i => eLpNorm
        (fun x => fderiv ℝ (f i) x (basisVec j) - u.toH1Function.grad x j) 2
        (volume.restrict Q)) atTop (𝓝 0) :=
  ⟨u.approx, u.approx_smooth, u.approx_hasCompactSupport, u.approx_support_subset, u.tendsto_approx,
    u.tendsto_approx_grad⟩

end SpontaneousStochasticity.Holdercut
