module

public import SpontaneousStochasticity.Interfaces.Killedgraph
import SpontaneousStochasticity.Reversal.Evaluation
import SpontaneousStochasticity.Statements.Defs.IsInviscidLimitFamily
import SpontaneousStochasticity.Statements.Defs.IsViscousPathFamily
import SpontaneousStochasticity.Statements.Defs.InviscidSpreadingLength
import SpontaneousStochasticity.Shell.Actions
import Homogenization.Ambient.Euclidean
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.MeasureTheory.Measure.GiryMonad
import SpontaneousStochasticity.Interfaces.Tailroot
import SpontaneousStochasticity.Shell.SampleSpace
import Algsuperdiff.Section5.Support.SolutionCoefficientContinuity
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Data.EReal.Inv
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.MeasureTheory.Measure.Portmanteau
import SpontaneousStochasticity.Viscous.Assembly.PathLawMeasurable
import Mathlib.Probability.Kernel.MeasurableIntegral
import MarkovProcess.Path.ExitTimeShift

/-! # Borel path laws and transition integrals -/

public section

namespace SpontaneousStochasticity.Killedgraph

open Filter Homogenization MarkovProcess MeasureTheory ProbabilityTheory Set TopologicalSpace
open Interfaces.Event Interfaces.Killedgraph Interfaces.Lpselect
open scoped ENNReal NNReal Topology

/-- At fixed sample, the selected law is Borel in the start. The viscous laws converge at
every start along the same deterministic sequence of positive viscosities. -/
theorem measurable_killedgraph_selectedLaw {d : ℕ} (hd : 2 ≤ d) {gamma : ℝ}
    (hg : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32) {j : OmegaReg d gamma} {L : Vec d → PathLaw d}
    (hL : isSelectedPathLaw hd hg j L) : Measurable L := by
  let nu (n : ℕ) : Ioi (0 : ℝ) :=
    ⟨1 / ((n : ℝ) + 1), by change 0 < 1 / ((n : ℝ) + 1); positivity⟩
  have hnu : Tendsto nu atTop (comap Subtype.val (𝓝[>] (0 : ℝ))) :=
    tendsto_comap_iff.mpr (tendsto_nhdsWithin_iff.mpr
      ⟨tendsto_one_div_add_atTop_nhds_zero_nat, Eventually.of_forall fun n => (nu n).2⟩)
  have hBorel : @Measurable _ _ inferInstance (borel (PathLaw d)) L := by
    let : MetricSpace (ContinuousPath (Vec d)) := metrizableSpaceMetric _
    let : MeasurableSpace (PathLaw d) := borel (PathLaw d)
    let : BorelSpace (PathLaw d) := ⟨rfl⟩
    exact measurable_of_tendsto_metrizable
      (f := fun n => Viscous.livePathLawFor hd hg j (nu n))
      (fun n => (Viscous.measurable_uncurry_viscousPathLaw hd hg (nu n)).comp
        (measurable_const.prodMk measurable_id))
      (tendsto_pi_nhds.mpr fun x => (hL x).comp hnu)
  exact (Reversal.measurable_reversal_toMeasure hBorel).subtype_mk

private theorem killedgraph_integrable_bounded {d : ℕ} (L : Vec d → PathLaw d)
    (Q : Opens (Vec d)) (t : ℝ≥0) {f : Vec d → ℝ} (hf : Measurable f)
    {b : ℝ} (hb : ∀ x, ‖f x‖ ≤ b) (x : Vec d) :
    Integrable (fun w : ContinuousPath (Vec d) => f (w t))
      ((L x).toMeasure.restrict {w | (t : ℝ≥0∞) < ContinuousPath.exitTime (Q : Set _) w}) := by
  apply (integrable_const b).mono' (hf.comp (ContinuousPath.continuous_eval t).measurable
    |>.aestronglyMeasurable)
  exact ae_of_all _ fun w => hb (w t)

/-- The real integral over survival is measurable in the start for all Borel data. -/
theorem measurable_killedgraph_setIntegral {d : ℕ} (L : Vec d → PathLaw d)
    (hL : Measurable L) (Q : Opens (Vec d)) (t : ℝ≥0) {f : Vec d → ℝ}
    (hf : Measurable f) :
    Measurable (fun x => ∫ w in {w : ContinuousPath (Vec d) |
      (t : ℝ≥0∞) < ContinuousPath.exitTime (Q : Set _) w}, f (w t) ∂(L x).toMeasure) := by
  let K : ProbabilityTheory.Kernel (Vec d) (ContinuousPath (Vec d)) :=
    ⟨fun x => (L x).toMeasure, measurable_subtype_coe.comp hL⟩
  let B := {w : ContinuousPath (Vec d) | (t : ℝ≥0∞) < ContinuousPath.exitTime (Q : Set _) w}
  have hB : MeasurableSet B := ContinuousPath.measurableSet_lt_exitTime _ Q.isOpen t
  have hobs : Measurable (B.indicator (fun w : ContinuousPath (Vec d) => f (w t))) :=
    (hf.comp (ContinuousPath.continuous_eval t).measurable).indicator hB
  change Measurable (fun x => ∫ w in B, f (w t) ∂(L x).toMeasure)
  simp_rw [← integral_indicator hB]
  exact (hobs.stronglyMeasurable.integral_kernel (κ := K)).measurable

/-- Both bounded Borel path expectations are Borel in the start.
This clause has no conditional graph inputs. -/
theorem killedGraphSemigroupStmt_cond : killedGraphSemigroupStmt := by
  intro d hd gamma hg cells Aop Astar Adiss hA L hsign hsel _ j _ reverse signed M t f hf hbound
  obtain ⟨b, hb⟩ := hbound
  let Q := triadicCube d M
  have hfb : Measurable ((Q : Set (Vec d)).indicator f) := hf.indicator Q.isOpen.measurableSet
  have hb' (x : Vec d) : ‖(Q : Set (Vec d)).indicator f x‖ ≤ b := by
    by_cases hx : x ∈ (Q : Set (Vec d))
    · rw [indicator_of_mem hx]
      exact hb x
    · rw [indicator_of_notMem hx, norm_zero]
      exact (norm_nonneg (f x)).trans (hb x)
  have hL : Measurable (L signed) := measurable_killedgraph_selectedLaw hd hg (hsel signed)
  refine ⟨killedgraph_integrable_bounded (L signed) Q t hfb hb',
    killedgraph_integrable_bounded (L signed) ⊤ t hf hb, ?_, ?_⟩
  · exact measurable_killedgraph_setIntegral (L signed) hL Q t hfb
  · exact measurable_killedgraph_setIntegral (L signed) hL ⊤ t hf

end SpontaneousStochasticity.Killedgraph
