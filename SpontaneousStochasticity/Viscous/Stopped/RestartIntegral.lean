module

public import SpontaneousStochasticity.Statements.Defs.IsStrongMarkovPathFamily
public import MarkovProcess.Path.ExitTimeShift
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import Mathlib.Probability.Process.Stopping

/-! # Integrable observables under deterministic restart -/

public section

namespace SpontaneousStochasticity.Viscous

open Homogenization MarkovProcess MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

noncomputable section

variable {d : ℕ}

/-- The restarted law integrates an observable on the finite part of a stopping
time, with integrability taken under the shifted restricted measure. -/
theorem setIntegral_viscous_restart_at_stopping {L : Vec d → PathLaw d}
    {K : SubMarkovKernelSemigroup (Vec d)} (hM : IsStrongMarkovPathFamily L K)
    (x : Vec d) (τ : ContinuousPath (Vec d) → WithTop NNReal)
    (hτ : IsStoppingTime (ContinuousPath.canonicalFiltration (alpha := Vec d)) τ)
    (ht : Measurable (fun w => (τ w).untopD 0))
    (S : Set (ContinuousPath (Vec d))) (hS : MeasurableSet[hτ.measurableSpace] S)
    {F : ContinuousPath (Vec d) → ℝ} (hF : Measurable F)
    (hI : IntegrableOn (fun w => F (ContinuousPath.shift ((τ w).untopD 0) w))
      (S ∩ {w | τ w < ⊤}) (L x).toMeasure) :
    (∫ w in S ∩ {w | τ w < ⊤}, F (ContinuousPath.shift ((τ w).untopD 0) w) ∂(L x).toMeasure) =
      ∫ w in S ∩ {w | τ w < ⊤}, (∫ v, F v ∂(L (w ((τ w).untopD 0))).toMeasure)
        ∂(L x).toMeasure := by
  let μ := (L x).toMeasure.restrict (S ∩ {w | τ w < ⊤})
  let σ (w : ContinuousPath (Vec d)) := ContinuousPath.shift ((τ w).untopD 0) w
  have heval : Measurable (fun w : ContinuousPath (Vec d) => w ((τ w).untopD 0)) :=
    ContinuousEval.continuous_eval.measurable.comp (measurable_id.prodMk ht)
  let κ : Kernel (ContinuousPath (Vec d)) (ContinuousPath (Vec d)) :=
    ⟨fun w => (L (w ((τ w).untopD 0))).toMeasure, measurable_subtype_coe.comp (hM.1.comp heval)⟩
  have hmap : μ.map σ = (κ ∘ₖ Kernel.const Unit μ) () := by
    rw [Kernel.comp_apply, Kernel.const_apply]
    exact hM.2.2.2.2 x τ hτ S hS
  have hσ : Measurable σ :=
    ContinuousPath.continuous_shift.measurable.comp (ht.prodMk measurable_id)
  have hInt : Integrable F (μ.map σ) :=
    (integrable_map_measure hF.aestronglyMeasurable hσ.aemeasurable).mpr hI
  calc
    _ = ∫ v, F v ∂(μ.map σ) := (integral_map hσ.aemeasurable hF.aestronglyMeasurable).symm
    _ = _ := by
      rw [hmap] at hInt ⊢
      exact Kernel.integral_comp hInt

/-- The finite-part Markov property gives the integral of a shifted observable on
an event at time `t`, assuming integrability of the shifted observable there. -/
theorem setIntegral_viscous_restart {L : Vec d → PathLaw d}
    {K : SubMarkovKernelSemigroup (Vec d)} (hM : IsStrongMarkovPathFamily L K)
    (x : Vec d) (t : NNReal) (S : Set (ContinuousPath (Vec d)))
    (hS : MeasurableSet[ContinuousPath.canonicalFiltration (alpha := Vec d) t] S)
    {F : ContinuousPath (Vec d) → ℝ} (hF : Measurable F)
    (hI : IntegrableOn (fun w => F (ContinuousPath.shift t w)) S (L x).toMeasure) :
    (∫ w in S, F (ContinuousPath.shift t w) ∂(L x).toMeasure) =
      ∫ w in S, (∫ v, F v ∂(L (w t)).toMeasure) ∂(L x).toMeasure := by
  have hτ : IsStoppingTime (ContinuousPath.canonicalFiltration (alpha := Vec d))
      (fun _ => (t : WithTop NNReal)) := isStoppingTime_const _ _
  have hS' : MeasurableSet[hτ.measurableSpace] S := by
    rwa [IsStoppingTime.measurableSpace_const]
  simpa only [WithTop.coe_lt_top, ofPred_true, inter_univ, WithTop.untopD_coe] using
    setIntegral_viscous_restart_at_stopping hM x _ hτ measurable_const S hS' hF (by
      simpa only [WithTop.coe_lt_top, ofPred_true, inter_univ, WithTop.untopD_coe] using hI)

end

end SpontaneousStochasticity.Viscous
