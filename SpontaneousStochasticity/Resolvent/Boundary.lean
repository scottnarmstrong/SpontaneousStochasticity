module

public import SpontaneousStochasticity.Statements.Defs.OpenCube
public import Algsuperdiff.StochasticProcess.Common.DivergenceForm.ScalarWeakSolution
public import Mathlib.Analysis.Matrix.MeasurableSpace
import Algsuperdiff.StochasticProcess.Common.Regularity.Freezing.BoundaryClosedCubeRepresentative

/-!
# Continuous representatives on the closed cube

This specializes the ABK boundary representative theorem to centered cubes
and to the scalar weak predicate used for path laws.
-/

public section

namespace SpontaneousStochasticity.Resolvent

open DivergenceFormProcess.Form Homogenization MeasureTheory
open Algsuperdiff.StochasticProcess.Common.Regularity
open Algsuperdiff.StochasticProcess.Common.Regularity.Freezing
open Algsuperdiff.StochasticProcess.Common.Regularity.Ported
open scoped ENNReal

variable {d : ℕ}

private theorem centered_cube_eq_axis (z : Vec d) (r : ℝ) :
    openCube z r = axisCube (fun i => z i - r / 2) r := by
  unfold openCube axisCube
  congr 1
  funext i
  congr 1
  ring

private theorem closure_axis_eq (z : Vec d) {r : ℝ} (hr : 0 < r) :
    closure (axisCube z r) = {x | MemAxisCubeClosure z r x} := by
  unfold axisCube
  rw [closure_pi_set]
  ext x
  simp only [Set.mem_pi, Set.mem_univ, true_implies, Set.mem_ofPred_eq, MemAxisCubeClosure]
  have hi (i : Fin d) : z i ≠ z i + r := ne_of_lt (lt_add_of_pos_right _ hr)
  simp only [closure_Ioo (hi _), Set.mem_Icc]

private theorem axisScalar_boundary_rep [NeZero d] (hd : 2 ≤ d) (c : Vec d) {r : ℝ} (hr : 0 < r)
    {nu : ℝ} (hnu : 0 < nu) {a : CoeffField d} (ha : Measurable a)
    (hs : ∀ x, symmPart (a x) = nu • (1 : Mat d))
    (hc : ContinuousOn (fun x => a x - nu • (1 : Mat d)) (closure (axisCube c r)))
    {g : Vec d → ℝ} (hg : MemLp g ∞ (volume.restrict (axisCube c r)))
    {u : H10Function (axisCube c r)}
    (hu : IsScalarForcedWeakSolution a (axisCube c r) g u.toH1Function) :
    ∃ v : C(closure (axisCube c r), ℝ),
      (∀ x : closure (axisCube c r), (x : Vec d) ∉ axisCube c r → v x = 0) ∧
      (∀ᵐ x ∂volume.restrict (axisCube c r),
        ∀ hx : x ∈ closure (axisCube c r), u.toH1Function.toFun x = v ⟨x, hx⟩) := by
  have hc' : ContinuousOn (fun x => a x - nu • (1 : Mat d))
      {x | MemAxisCubeClosure c r x} := by
    rwa [closure_axis_eq c hr] at hc
  let M := (eLpNorm g ∞ (volume.restrict (axisCube c r))).toReal
  have hgM : ∀ᵐ x ∂volume.restrict (axisCube c r), |g x| ≤ M := by
    filter_upwards [ae_le_eLpNormEssSup (f := g) (μ := volume.restrict (axisCube c r))]
      with x hx
    rw [← Real.norm_eq_abs, ← toReal_enorm]
    exact ENNReal.toReal_mono hg.eLpNorm_ne_top (by rwa [eLpNorm_exponent_top hg.aestronglyMeasurable])
  have hweak : IsMatrixDivFormWeakSolutionZerothOrderOn a (axisCube c r)
      u.toH1Function g 0 := by
    intro w
    simpa only [Pi.zero_apply, vecDot_zero_left, integral_zero, sub_zero] using hu.2 w
  obtain ⟨V, hV, hae, hboundary⟩ :=
    exists_closedCube_representative_continuousCoeff hd c hr hnu ha hs hc'
      ENNReal.toReal_nonneg hg hgM hweak
  have hV' : ContinuousOn V (closure (axisCube c r)) := by
    rwa [closure_axis_eq c hr]
  let v : C(closure (axisCube c r), ℝ) :=
    ⟨fun x => V x, hV'.domRestrict⟩
  refine ⟨v, ?_, ?_⟩
  · intro x hx
    exact hboundary x ((closure_axis_eq c hr).subset x.property) hx
  · exact hae.symm.mono fun _ hx _ => hx

/-- Every scalar weak solution with essentially bounded residual forcing has
a representative in the closed-cube carrier used by the path law. -/
theorem killedWeak_boundary_rep [NeZero d] (hd : 2 ≤ d) (z : Vec d) {r : ℝ} (hr : 0 < r)
    {nu : ℝ} (hnu : 0 < nu) {a : CoeffField d} (ha : Measurable a)
    (hs : ∀ x, symmPart (a x) = nu • (1 : Mat d))
    (hc : ContinuousOn (fun x => a x - nu • (1 : Mat d)) (closure (openCube z r)))
    {g : Vec d → ℝ} (hg : MemLp g ∞ (volume.restrict (openCube z r)))
    {u : H10Function (openCube z r)}
    (hu : IsScalarForcedWeakSolution a (openCube z r) g u.toH1Function) :
    ∃ v : C(closure (openCube z r), ℝ),
      (∀ x : closure (openCube z r), (x : Vec d) ∉ openCube z r → v x = 0) ∧
      (∀ᵐ x ∂volume.restrict (openCube z r),
        ∀ hx : x ∈ closure (openCube z r), u.toH1Function.toFun x = v ⟨x, hx⟩) := by
  revert hc hg u
  rw [centered_cube_eq_axis]
  intro hc hg u hu
  exact axisScalar_boundary_rep hd (fun i => z i - r / 2) hr hnu ha hs hc hg hu

end SpontaneousStochasticity.Resolvent
