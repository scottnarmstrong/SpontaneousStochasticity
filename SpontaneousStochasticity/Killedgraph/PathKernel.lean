module

public import SpontaneousStochasticity.Killedgraph.Kernel
public import SpontaneousStochasticity.Interfaces.Invariance
public import SpontaneousStochasticity.Interfaces.Pathmod
public import Mathlib.Probability.Kernel.Basic
import MarkovProcess.Killed.Kernel
import MarkovProcess.Kernel.Operator
import Mathlib.Probability.Kernel.Composition.MeasureComp

/-! # The sub-Markov transition kernels obtained by restricting to survival -/

public section

namespace SpontaneousStochasticity.Killedgraph

open Homogenization MarkovProcess MeasureTheory ProbabilityTheory Set TopologicalSpace
open Interfaces.Event Interfaces.Invariance Interfaces.Pathmod
open scoped ENNReal NNReal ProbabilityTheory

variable {d : ℕ}

/-- The endpoint law after restricting paths to the strict survival event. -/
noncomputable def killedgraphEndpointKernel (L : Vec d → PathLaw d) (hL : Measurable L)
    (Q : Opens (Vec d)) (t : ℝ≥0) : Kernel (Vec d) (Vec d) :=
  Kernel.map
    ((⟨fun x => (L x).toMeasure, measurable_subtype_coe.comp hL⟩ :
      Kernel (Vec d) (ContinuousPath (Vec d))).restrict
      (ContinuousPath.measurableSet_lt_exitTime _ Q.isOpen t))
    (fun w : ContinuousPath (Vec d) => w t)

theorem killedgraphEndpointKernel_eq_map (L : Vec d → PathLaw d) (hL : Measurable L)
    (Q : Opens (Vec d)) (t : ℝ≥0) (x : Vec d) :
    killedgraphEndpointKernel L hL Q t x =
      ((L x).toMeasure.restrict
        {w : ContinuousPath (Vec d) | (t : ℝ≥0∞) < ContinuousPath.exitTime (Q : Set _) w}).map
        (fun w => w t) := by
  have he : Measurable (fun w : ContinuousPath (Vec d) => w t) :=
    ContinuousPath.measurable_coordinateProcess t
  simp only [killedgraphEndpointKernel, Kernel.map_apply _ he, Kernel.restrict_apply]
  rfl

theorem killedgraphEndpointKernel_apply (L : Vec d → PathLaw d) (hL : Measurable L)
    (Q : Opens (Vec d)) (t : ℝ≥0) (x : Vec d) {B : Set (Vec d)} (hB : MeasurableSet B) :
    killedgraphEndpointKernel L hL Q t x B =
      (L x).toMeasure (ContinuousPath.killedEvent (Q : Set (Vec d)) t B) := by
  have he : Measurable (fun w : ContinuousPath (Vec d) => w t) :=
    ContinuousPath.measurable_coordinateProcess t
  rw [killedgraphEndpointKernel_eq_map, Measure.map_apply he hB,
    Measure.restrict_apply (he hB)]
  congr 1
  ext w
  simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_ofPred_eq,
    ContinuousPath.mem_killedEvent_iff, and_comm]

theorem killedgraphEndpointKernel_isSubMarkov (L : Vec d → PathLaw d) (hL : Measurable L)
    (Q : Opens (Vec d)) (t : ℝ≥0) : IsSubMarkovKernel (killedgraphEndpointKernel L hL Q t) :=
  fun x => (killedgraphEndpointKernel_apply L hL Q t x MeasurableSet.univ).trans_le prob_le_one

/-- Composition of killed endpoint kernels from the deterministic future-path
identity. -/
theorem killedgraphEndpointKernel_add_cond (h_future : limitMarkovFutureLawStmt)
    (hd : 2 ≤ d) {gamma : ℝ} (hg : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32)
    {A : Set (ShellSequence d)} (hA : A ⊆ OmegaReg d gamma)
    (L : A → Vec d → PathLaw d) (hsel : selectedOnEvent hd hg hA L)
    (hcompact : ∀ j : A, Interfaces.Markov.selectedCompactUniform hd hg ⟨j.1, hA j.2⟩ (L j))
    (j : A) (hL : Measurable (L j)) (Q : Opens (Vec d)) (s t : ℝ≥0) :
    killedgraphEndpointKernel (L j) hL Q (s + t) =
      (killedgraphEndpointKernel (L j) hL Q t).comp
        (killedgraphEndpointKernel (L j) hL Q s) := by
  refine Kernel.ext fun x => Measure.ext fun B hB => ?_
  let E := ContinuousPath.killedEvent (Q : Set (Vec d)) t B
  have hE : MeasurableSet E := ContinuousPath.measurableSet_killedEvent _ Q.isOpen t hB
  have hshift := ContinuousPath.measurable_shift_fixed (alpha := Vec d) s
  have hEval : Measurable (fun w : ContinuousPath (Vec d) => w s) :=
    ContinuousPath.measurable_coordinateProcess s
  have hpath : Measurable (fun w : ContinuousPath (Vec d) => (L j (w s)).toMeasure) :=
    measurable_subtype_coe.comp (hL.comp hEval)
  have hrestart := congrArg (fun μ : Measure (ContinuousPath (Vec d)) => μ E)
    (h_future d hd gamma hg A hA L hsel hcompact j x s _
      (ContinuousPath.measurableSet_lt_exitTime_canonicalFiltration _ Q.isOpen s))
  rw [Measure.map_apply hshift hE, Measure.restrict_apply (hshift hE),
    Measure.bind_apply hE hpath.aemeasurable] at hrestart
  rw [killedgraphEndpointKernel_apply _ _ _ _ _ hB, ContinuousPath.killedEvent_add,
    Kernel.comp_apply' _ _ _ hB]
  simp_rw [killedgraphEndpointKernel_apply _ _ _ t _ hB]
  have hm : Measurable (fun y => (L j y).toMeasure E) :=
    (Measure.measurable_coe hE).comp (measurable_subtype_coe.comp hL)
  change _ = ∫⁻ y, (L j y).toMeasure E ∂killedgraphEndpointKernel (L j) hL Q s x
  rw [killedgraphEndpointKernel_eq_map, lintegral_map hm hEval]
  exact hrestart

/-- Lebesgue invariance of the un-killed law implies subinvariance on the cube. -/
theorem killedgraphEndpointKernel_subinvariant (L : Vec d → PathLaw d) (hL : Measurable L)
    (hInv : hasDissipationLebesgueInvariance L) (Q : Opens (Vec d)) (t : ℝ≥0) :
    killedgraphEndpointKernel L hL Q t ∘ₘ (volume.restrict (Q : Set (Vec d))) ≤
      volume.restrict (Q : Set (Vec d)) := by
  let K := killedgraphEndpointKernel L hL Q t
  apply Measure.le_iff.2
  intro B hB
  have hBQ : MeasurableSet (B ∩ (Q : Set (Vec d))) := hB.inter Q.isOpen.measurableSet
  change ((volume.restrict (Q : Set (Vec d))).bind K) B ≤ _
  rw [Measure.bind_apply hB K.aemeasurable, Measure.restrict_apply hB]
  calc
    (∫⁻ x in (Q : Set (Vec d)), K x B) ≤ ∫⁻ x, K x B :=
      lintegral_mono' Measure.restrict_le_self le_rfl
    _ ≤ ∫⁻ x : Vec d, ∫⁻ w, (B ∩ (Q : Set (Vec d))).indicator (fun _ => (1 : ℝ≥0∞)) (w t) ∂(L x).toMeasure := by
      apply lintegral_mono
      intro x
      change killedgraphEndpointKernel L hL Q t x B ≤ _
      rw [killedgraphEndpointKernel_apply _ _ _ _ _ hB]
      change _ ≤ ∫⁻ w, ((fun w : ContinuousPath (Vec d) => w t) ⁻¹'
        (B ∩ (Q : Set (Vec d)))).indicator (fun _ => (1 : ℝ≥0∞)) w ∂(L x).toMeasure
      have he : Measurable (fun w : ContinuousPath (Vec d) => w t) :=
        ContinuousPath.measurable_coordinateProcess t
      change _ ≤ ∫⁻ w, ((fun w : ContinuousPath (Vec d) => w t) ⁻¹'
        (B ∩ (Q : Set (Vec d)))).indicator 1 w ∂(L x).toMeasure
      rw [lintegral_indicator_one (he hBQ)]
      apply measure_mono
      intro w hw
      obtain ⟨ht, htB⟩ := (ContinuousPath.mem_killedEvent_iff _ _ _ _).mp hw
      exact ⟨htB, ContinuousPath.mem_of_lt_exitTime _ w t ht⟩
    _ = volume (B ∩ (Q : Set (Vec d))) := by
      exact (hInv t _ (measurable_const.indicator hBQ)).trans (lintegral_indicator_one hBQ)

end SpontaneousStochasticity.Killedgraph
