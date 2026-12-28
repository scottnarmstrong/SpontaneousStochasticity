module

public import SpontaneousStochasticity.PathResults.Interfaces.SelectionData
import SpontaneousStochasticity.Markov.FiniteRestart
import Mathlib.Probability.Kernel.MeasurableLIntegral

/-! # Evaluation kernels and strong restart for continuous Markov families -/

public section

namespace SpontaneousStochasticity.PathResults.Selection

open Homogenization Markov MarkovProcess MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal ProbabilityTheory

private theorem evaluation_joint {d : ℕ}
    (Q : Kernel (Vec d) (ContinuousPath (Vec d))) [IsMarkovKernel Q] :
    Measurable (fun p : ℝ≥0 × Vec d => Q.map (ContinuousPath.eval p.1) p.2) := by
  apply Measure.measurable_of_measurable_coe
  intro B hB
  have he : Measurable (fun p : (ℝ≥0 × Vec d) × ContinuousPath (Vec d) => p.2 p.1.1) :=
    (continuous_snd.eval continuous_fst.fst).measurable
  let G (p : (ℝ≥0 × Vec d) × ContinuousPath (Vec d)) :=
    ((fun z : (ℝ≥0 × Vec d) × ContinuousPath (Vec d) => z.2 z.1.1) ⁻¹' B).indicator (fun _ => (1 : ℝ≥0∞)) p
  have hG : Measurable G := measurable_const.indicator (he hB)
  convert hG.lintegral_kernel_prod_right' (κ := Q.prodMkLeft ℝ≥0) using 1
  funext p
  rw [Kernel.map_apply' _ (ContinuousPath.continuous_eval p.1).measurable _ hB]
  change (Q p.2) ((ContinuousPath.eval p.1) ⁻¹' B) =
    ∫⁻ w, G (p, w) ∂Q.prodMkLeft ℝ≥0 p
  rw [Kernel.prodMkLeft_apply]
  have htest (w : ContinuousPath (Vec d)) :
      G (p, w) = ((ContinuousPath.eval p.1) ⁻¹' B).indicator (fun _ => (1 : ℝ≥0∞)) w := rfl
  simp only [htest, lintegral_indicator ((ContinuousPath.continuous_eval p.1).measurable hB),
    lintegral_const, Measure.restrict_apply MeasurableSet.univ, univ_inter, one_mul]

private theorem evaluation_zero {d : ℕ}
    (Q : Kernel (Vec d) (ContinuousPath (Vec d))) [IsMarkovKernel Q]
    (hstart : ∀ x, Q x {w : ContinuousPath (Vec d) | w 0 = x} = 1) :
    Q.map (ContinuousPath.eval 0) = Kernel.id := by
  ext x : 1
  rw [Kernel.map_apply _ (ContinuousPath.continuous_eval 0).measurable, Kernel.id_apply]
  have hS : MeasurableSet {w : ContinuousPath (Vec d) | w 0 = x} :=
    (isClosed_eq (ContinuousPath.continuous_eval 0) continuous_const).measurableSet
  have he : ContinuousPath.eval 0 =ᵐ[Q x] fun _ => x :=
    (mem_ae_iff_prob_eq_one hS).mpr (hstart x)
  rw [Measure.map_congr he]
  simp

private theorem evaluation_add {d : ℕ}
    (Q : Kernel (Vec d) (ContinuousPath (Vec d))) (t s : ℝ≥0)
    (hR : ∀ x, (Q x).map (ContinuousPath.shift t) =
      (Q.comap (ContinuousPath.eval t) (ContinuousPath.continuous_eval t).measurable) ∘ₘ Q x) :
    Q.map (ContinuousPath.eval (t + s)) =
      (Q.map (ContinuousPath.eval s)).comp (Q.map (ContinuousPath.eval t)) := by
  have ht := (ContinuousPath.continuous_eval (alpha := Vec d) t).measurable
  have hs := (ContinuousPath.continuous_eval (alpha := Vec d) s).measurable
  have hts := (ContinuousPath.continuous_eval (alpha := Vec d) (t + s)).measurable
  have hshift := ContinuousPath.measurable_shift_fixed (alpha := Vec d) t
  ext x B hB
  have h := congrArg (fun μ : Measure (ContinuousPath (Vec d)) => μ.map (ContinuousPath.eval s) B)
    (hR x)
  rw [Measure.map_map hs hshift, Measure.map_comp _ _ hs] at h
  have hcomp : ContinuousPath.eval s ∘ ContinuousPath.shift t =
      ContinuousPath.eval (alpha := Vec d) (t + s) :=
    funext fun w => ContinuousPath.shift_apply t s w
  rw [hcomp] at h
  rw [Kernel.map_apply' _ hts _ hB, ← Measure.map_apply hts hB, h,
    Kernel.comp_apply' _ _ _ hB, Kernel.map_apply _ ht, lintegral_map]
  · rw [Measure.bind_apply hB (Kernel.aemeasurable _)]
    congr with w
    rw [Kernel.map_apply' _ hs _ hB, Kernel.map_apply' _ hs _ hB, Kernel.comap_apply]
  · exact (Q.map (ContinuousPath.eval s)).measurable_coe hB
  · exact ht

/-- Lemma 7.5, Step 6. The evaluation kernels of a continuous Markov family
form a conservative semigroup and the laws restart at stopping times on
the event of finite stopping. -/
theorem strongMarkov {d : ℕ} {L : Family d} (hc : Continuous L) (h : markovFamily L) :
    ∃ K : SubMarkovKernelSemigroup (Vec d), IsStrongMarkovPathFamily L K := by
  let Q := selectedPathKernel L h.1
  have hr (x : Vec d) (t : ℝ≥0) :
      (Q x).map (ContinuousPath.shift t) =
        (Q.comap (ContinuousPath.eval t) (ContinuousPath.continuous_eval t).measurable) ∘ₘ Q x := by
    have hfull := h.2.2 x t univ MeasurableSet.univ
    simp only [Measure.restrict_univ] at hfull
    exact hfull
  let : ∀ t : ℝ≥0, IsMarkovKernel (Q.map (ContinuousPath.eval t)) :=
    fun t => Kernel.IsMarkovKernel.map Q (ContinuousPath.continuous_eval t).measurable
  let K : SubMarkovKernelSemigroup (Vec d) :=
    { kernel := fun t => Q.map (ContinuousPath.eval t)
      measurable_kernel := evaluation_joint Q
      kernel_zero := evaluation_zero Q h.2.1
      kernel_add := fun t s => evaluation_add Q t s (fun x => hr x t)
      isSubMarkovKernel := fun t x => le_of_eq (measure_univ (μ := Q.map (ContinuousPath.eval t) x)) }
  refine ⟨K, h.1, fun t x => measure_univ (μ := Q.map (ContinuousPath.eval t) x), h.2.1, ?_, ?_⟩
  · intro t x
    exact (Kernel.map_apply Q (ContinuousPath.continuous_eval t).measurable x).symm
  · intro x τ hτ B hB
    exact selected_restart_lt_top L hc h.1 x (h.2.2 x) τ hτ B hB

end SpontaneousStochasticity.PathResults.Selection
