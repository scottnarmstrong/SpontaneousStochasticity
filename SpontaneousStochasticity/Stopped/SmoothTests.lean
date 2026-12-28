module

public import SpontaneousStochasticity.Statements.Defs.OpenCube
public import Mathlib.Analysis.Distribution.TestFunction
public import Mathlib.MeasureTheory.Measure.Typeclasses.Finite
import Mathlib.Geometry.Manifold.SmoothApprox
import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real

/-! # Smooth tests determine finite measures on the open cube -/

public section

namespace SpontaneousStochasticity.Stopped

open Homogenization MeasureTheory Set TopologicalSpace
open scoped CompactlySupported Distributions

private theorem stopped_approximate_compact_test {d : ℕ} (Q : Opens (Vec d))
    (f : C_c(Q, ℝ)) {ε : ℝ} (hε : 0 < ε) :
    ∃ g : 𝓓(Q, ℝ), ∀ y : Q, dist (g y.1) (f y) < ε := by
  let F : Vec d → ℝ := Subtype.val.extend (⇑f) 0
  have hc : Continuous F := HasCompactSupport.continuous_extend_zero Q.isOpen f.continuous f.hasCompactSupport
  have hK : HasCompactSupport F := f.hasCompactSupport.extend_zero continuous_subtype_val
  have hQ : tsupport F ⊆ (Q : Set (Vec d)) := by
    rw [f.hasCompactSupport.tsupport_extend_zero continuous_subtype_val Subtype.val_injective]
    exact Subtype.coe_image_subset _ _
  obtain ⟨g, hg, hdist, hsupp⟩ :=
    hc.exists_contDiff_approx ⊤ continuous_const (fun _ => hε)
  have hsub : tsupport g ⊆ tsupport F := closure_mono hsupp
  refine ⟨⟨g, hg, hK.mono hsupp, hsub.trans hQ⟩, fun y => ?_⟩
  have hy : F y.1 = f y := Subtype.val_injective.extend_apply _ _ _
  simpa only [TestFunction.coe_mk, hy] using hdist y.1

/-- Finite Borel measures on the cube are determined by the restrictions of ambient
smooth functions whose compact supports lie in the cube. -/
theorem stopped_measure_eq_of_smooth_tests {d : ℕ} (Q : Opens (Vec d))
    (μ ν : Measure Q) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : ∀ g : 𝓓(Q, ℝ), (∫ y : Q, g y.1 ∂μ) = ∫ y : Q, g y.1 ∂ν) :
    μ = ν := by
  let : LocallyCompactSpace Q := Q.isOpen.locallyCompactSpace
  apply Measure.ext_of_integral_eq_on_compactlySupported
  intro f
  apply eq_of_forall_dist_le
  intro ε hε
  let C := μ.real univ + ν.real univ + 1
  have hC : 0 < C := by dsimp [C]; positivity
  obtain ⟨g, hg⟩ := stopped_approximate_compact_test Q f (div_pos hε hC)
  have hg_int (ρ : Measure Q) [IsFiniteMeasure ρ] : Integrable (fun y : Q => g y.1) ρ := by
    obtain ⟨b, hb⟩ := g.hasCompactSupport.exists_bound_of_continuous g.continuous
    exact Integrable.of_bound (g.continuous.comp continuous_subtype_val).aestronglyMeasurable b
      (Filter.Eventually.of_forall fun y => hb y.1)
  have hclose (ρ : Measure Q) [IsFiniteMeasure ρ] :
      dist (∫ y : Q, f y ∂ρ) (∫ y : Q, g y.1 ∂ρ) ≤ ε / C * ρ.real univ := by
    rw [dist_eq_norm, ← integral_sub f.integrable (hg_int ρ)]
    apply norm_integral_le_of_norm_le_const
    exact Filter.Eventually.of_forall fun y => by
      rw [← dist_eq_norm, dist_comm]
      exact (hg y).le
  calc
    _ ≤ dist (∫ y : Q, f y ∂μ) (∫ y : Q, g y.1 ∂μ) +
        dist (∫ y : Q, g y.1 ∂μ) (∫ y : Q, f y ∂ν) := dist_triangle _ _ _
    _ ≤ ε / C * μ.real univ + ε / C * ν.real univ := by
      rw [h g, dist_comm (∫ y : Q, g y.1 ∂ν)]
      exact add_le_add (by simpa only [h g] using hclose μ) (hclose ν)
    _ = ε / C * (μ.real univ + ν.real univ) := (mul_add ..).symm
    _ ≤ ε / C * C := mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one)
      (div_pos hε hC).le
    _ = ε := div_mul_cancel₀ _ hC.ne'

end SpontaneousStochasticity.Stopped
