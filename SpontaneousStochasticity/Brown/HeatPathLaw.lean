module

public import SpontaneousStochasticity.Brown.Feller
public import SpontaneousStochasticity.Brown.Regularity
import SpontaneousStochasticity.Brown.FiniteMarginals
import MarkovProcess.Trajectory.Equivariance
import MarkovProcess.Path.MeasureIdentification

/-!
# Identification of the product Brownian path law

The process of the product heat semigroup and the product of scaled real
Brownian paths have the same finite-dimensional distributions. Continuity
of paths identifies the two laws on `PathLaw`.
-/

public section

namespace SpontaneousStochasticity.Brown

open Homogenization MarkovProcess MarkovProcess.SubMarkovKernelSemigroup
open MeasureTheory ProbabilityTheory
open scoped NNReal

variable {d n : ℕ}

private theorem brownianPathLaw_finiteTime (sigma : Set.Ioi (0 : ℝ))
    (times : FiniteOrderedTimes n) (x : Vec d) :
    (brownianPathLaw sigma x).toMeasure.map
        (ContinuousPath.finiteEvaluation (fun i => times i)) =
      finiteTimeKernel (brownianHeatSemigroup d sigma) times x := by
  let a := brownianVarianceRate sigma
  have ha : 0 < a := NNReal.coe_pos.mp (mul_pos (by norm_num) sigma.property)
  let tr := fun p : Fin n → Vec d => fun (i : Fin d) t => p t i
  have htr : Measurable tr := measurable_pi_iff.mpr fun i => measurable_pi_iff.mpr fun t =>
    (measurable_pi_apply i).comp (measurable_pi_apply t)
  have heval : Measurable (ContinuousPath.finiteEvaluation (α := Vec d) (fun i => times i)) :=
    ContinuousPath.measurable_finiteEvaluation _
  have hind : Function.Injective tr := fun _ _ h => funext fun t => funext fun i =>
    congrFun (congrFun h i) t
  apply (htr.measurableEmbedding hind).map_injective
  rw [brownianHeat_finiteTime_map_transpose sigma ha times x, Measure.map_map htr heval]
  change ((Measure.pi fun i => brownianMotion (x i)).map (brownianCoordinatePath sigma)).map _ = _
  rw [Measure.map_map (htr.comp heval) (brownianCoordinatePath_continuous sigma).measurable]
  let times' := times.rescale a ha
  change (Measure.pi fun i => brownianMotion (x i)).map
    (fun p i t => p i (times' t)) = _
  have h (i : Fin d) : Measurable (fun p : ContinuousPath ℝ => fun t => p (times' t)) :=
    ContinuousPath.measurable_finiteEvaluation _
  have (i : Fin d) : IsProbabilityMeasure
      ((brownianMotion (x i)).map (fun p => fun t => p (times' t))) :=
    (Measure.isProbabilityMeasure_map_iff (h i).aemeasurable).2 inferInstance
  rw [Measure.pi_map_pi (fun i => (h i).aemeasurable)]
  congr 1
  funext i
  have hg := congrArg (fun K : Kernel ℝ (Fin n → ℝ) => K (x i))
    (isFellerKernelSemigroup_heatSemigroup.continuousProcess_map_finiteEvaluation_ordered
      heatSemigroup isConservative_heatSemigroup kolmogorovRegular_heatSemigroup times')
  rw [Kernel.map_apply _ (ContinuousPath.measurable_finiteEvaluation (α := ℝ)
    (fun t => times' t))] at hg
  exact hg

/-- The Brownian product path law is the canonical continuous process
of the scalar heat transition semigroup. -/
theorem brownianPathLaw_eq_continuousProcess (sigma : Set.Ioi (0 : ℝ)) (x : Vec d) :
    (brownianPathLaw sigma x).toMeasure =
      IsConservative.continuousProcess (brownianHeatSemigroup d sigma)
        (brownianHeatSemigroup_isConservative sigma) x := by
  let P := brownianHeatSemigroup d sigma
  let hP : P.IsConservative := brownianHeatSemigroup_isConservative sigma
  have hfinite {n : ℕ} (T : FiniteOrderedTimes n) :
      (brownianPathLaw sigma x).toMeasure.map (ContinuousPath.finiteEvaluation (fun i => T i)) =
        (IsConservative.continuousProcess P hP x).map
          (ContinuousPath.finiteEvaluation (fun i => T i)) := by
    have hc := congrArg (fun K : Kernel (Vec d) (Fin n → Vec d) => K x)
      ((brownianHeat_isFeller sigma).continuousProcess_map_finiteEvaluation_ordered P hP
        (brownianHeat_kolmogorovRegular sigma) T)
    rw [Kernel.map_apply _ (ContinuousPath.measurable_finiteEvaluation _)] at hc
    exact (brownianPathLaw_finiteTime sigma T x).trans hc.symm
  apply MarkovProcess.Measure.map_denseRestriction_injective
  apply MarkovProcess.Measure.eq_of_map_finiteRestriction_eq
  intro I
  let e := I.orderIsoOfFin rfl
  let T : FiniteOrderedTimes I.card := e.toOrderEmbedding.trans
    ((OrderEmbedding.subtype (fun t => t ∈ I)).trans DenseTime.castOrderEmbedding)
  let reindex (w : Fin I.card → Vec d) (i : I) := w (e.symm i)
  have hRe : Measurable reindex := measurable_pi_iff.mpr fun i => measurable_pi_apply (e.symm i)
  have hEval : Measurable (ContinuousPath.finiteEvaluation (α := Vec d) (fun i => T i)) :=
    ContinuousPath.measurable_finiteEvaluation _
  have hComp : I.restrict ∘ ContinuousPath.denseRestriction =
      reindex ∘ ContinuousPath.finiteEvaluation (α := Vec d) (fun i => T i) := by
    funext p i
    change p (DenseTime.castOrderEmbedding i.1) = p (DenseTime.castOrderEmbedding
      ((e (e.symm i) : I) : DenseTime))
    rw [OrderIso.apply_symm_apply]
  rw [Measure.map_map (Finset.measurable_restrict I) ContinuousPath.measurable_denseRestriction,
    Measure.map_map (Finset.measurable_restrict I) ContinuousPath.measurable_denseRestriction, hComp,
    ← Measure.map_map hRe hEval, ← Measure.map_map hRe hEval, hfinite T]

end SpontaneousStochasticity.Brown
