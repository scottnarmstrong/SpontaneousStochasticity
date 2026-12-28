module

public import SpontaneousStochasticity.Brown.Heat
public import MarkovProcess.FiniteTime.KernelEquivariance
import Mathlib.Probability.Independence.Integration

/-!
# Finite marginals of the product heat semigroup

At a finite ordered family of times, the heat trajectory law is the product
of the real heat trajectory laws with the same time scaling. Independence
across spatial coordinates is preserved at every transition.
-/

public section

namespace SpontaneousStochasticity.Brown

open Homogenization MarkovProcess MarkovProcess.SubMarkovKernelSemigroup
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal ProbabilityTheory

variable {d n : ℕ}

private theorem finiteTimeKernel_apply_succ {α : Type*} [MeasurableSpace α]
    (P : SubMarkovKernelSemigroup α) (hP : P.IsConservative)
    (times : FiniteOrderedTimes (n + 1)) (x : α)
    (S : Set (Fin (n + 1) → α)) (hS : MeasurableSet S) :
    finiteTimeKernel P times x S =
      ∫⁻ y, finiteTimeKernel P times.relativeTail y ((@Fin.cons n (fun _ : Fin (n + 1) => α) y) ⁻¹' S) ∂P (times 0) x := by
  let : IsMarkovKernel (P (times 0)) := hP.isMarkovKernel (times 0)
  let : IsMarkovKernel (finiteTimeKernel P times.relativeTail) :=
    hP.isMarkovKernel_finiteTimeKernel P times.relativeTail
  rw [finiteTimeKernel_succ, Kernel.mapOfMeasurable_eq_map,
    Kernel.map_apply' _ measurable_finCons x hS, Kernel.compProd_apply (hS.preimage measurable_finCons)]
  rfl

private theorem lintegral_brownian_pi_prod (mu : Fin d → Measure ℝ)
    [∀ i, IsProbabilityMeasure (mu i)] (g : Fin d → ℝ → ℝ≥0∞)
    (hg : ∀ i, Measurable (g i)) :
    ∫⁻ y : Vec d, ∏ i : Fin d, g i (y i) ∂Measure.pi mu =
      ∏ i : Fin d, ∫⁻ y, g i y ∂mu i := by
  have hi := iIndepFun_pi (μ := mu) (X := g) (fun i => (hg i).aemeasurable)
  rw [lintegral_prod_eq_prod_lintegral_of_indepFun Finset.univ _ hi
    (fun i => (hg i).comp (measurable_pi_apply i))]
  refine Finset.prod_congr rfl fun i _ => ?_
  exact (measurePreserving_eval mu i).lintegral_comp (hg i)

/-- Transposing the time and space indices separates the vector finite-time
law into the finite-time laws of the real heat semigroup. -/
theorem brownianHeat_finiteTime_map_transpose (sigma : Set.Ioi (0 : ℝ))
    (hRate : 0 < brownianVarianceRate sigma) (times : FiniteOrderedTimes n) (x : Vec d) :
    (finiteTimeKernel (brownianHeatSemigroup d sigma) times x).map
      (fun p i t => p t i) =
      Measure.pi (fun i => finiteTimeKernel heatSemigroup
        (times.rescale (brownianVarianceRate sigma) hRate) (x i)) := by
  let P := brownianHeatSemigroup d sigma
  let a := brownianVarianceRate sigma
  have hP : P.IsConservative := brownianHeatSemigroup_isConservative sigma
  induction n generalizing x with
  | zero =>
    let : IsMarkovKernel (finiteTimeKernel P times) := hP.isMarkovKernel_finiteTimeKernel P times
    have (i : Fin d) : IsProbabilityMeasure
        (finiteTimeKernel heatSemigroup (times.rescale a hRate) (x i)) := by
      let : IsMarkovKernel (finiteTimeKernel heatSemigroup (times.rescale a hRate)) :=
        isConservative_heatSemigroup.isMarkovKernel_finiteTimeKernel heatSemigroup _
      infer_instance
    have hm : Measurable (fun p : Fin 0 → Vec d => fun (i : Fin d) (t : Fin 0) => p t i) :=
      measurable_pi_iff.mpr fun i => measurable_pi_iff.mpr fun t =>
        (measurable_pi_apply i).comp (measurable_pi_apply t)
    let : IsProbabilityMeasure
        ((finiteTimeKernel P times x).map (fun p i t => p t i)) :=
      (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).2 inferInstance
    apply Measure.ext
    intro S _
    rcases S.eq_empty_or_nonempty with hS | ⟨z, hz⟩
    · simp [hS]
    · have hS : S = univ := eq_univ_of_forall fun w => (Subsingleton.elim z w) ▸ hz
      simp only [hS, measure_univ]
  | succ n ih =>
    let times' := times.rescale a hRate
    let Ptail := finiteTimeKernel P times.relativeTail
    let Htail := finiteTimeKernel heatSemigroup times'.relativeTail
    let : IsMarkovKernel Htail :=
      isConservative_heatSemigroup.isMarkovKernel_finiteTimeKernel heatSemigroup _
    let : IsMarkovKernel (finiteTimeKernel heatSemigroup times') :=
      isConservative_heatSemigroup.isMarkovKernel_finiteTimeKernel heatSemigroup _
    have (i : Fin d) : IsProbabilityMeasure (finiteTimeKernel heatSemigroup times' (x i)) :=
      inferInstance
    have hm : Measurable (fun p : Fin (n + 1) → Vec d => fun (i : Fin d) t => p t i) :=
      measurable_pi_iff.mpr fun i => measurable_pi_iff.mpr fun t =>
        (measurable_pi_apply i).comp (measurable_pi_apply t)
    symm
    apply Measure.pi_eq
    intro S hS
    rw [Measure.map_apply hm (MeasurableSet.univ_pi hS),
      finiteTimeKernel_apply_succ P hP times _ _ ((MeasurableSet.univ_pi hS).preimage hm),
      brownianHeatSemigroup_apply]
    let T (i : Fin d) (y : ℝ) : Set (Fin n → ℝ) := (@Fin.cons n (fun _ : Fin (n + 1) => ℝ) y) ⁻¹' S i
    have hT (i : Fin d) (y : ℝ) : MeasurableSet (T i y) :=
      (hS i).preimage (measurable_finCons.comp (measurable_const.prodMk measurable_id))
    have hg (i : Fin d) : Measurable (fun y => Htail y (T i y)) := by
      exact Htail.measurable_kernel_prodMk_left ((hS i).preimage measurable_finCons)
    have hInt (y : Vec d) :
        Ptail y ((@Fin.cons n (fun _ : Fin (n + 1) => Vec d) y) ⁻¹' ((fun p : Fin (n + 1) → Vec d => fun i t => p t i) ⁻¹'
          univ.pi S)) = ∏ i : Fin d, Htail (y i) (T i (y i)) := by
      let tr := fun p : Fin n → Vec d => fun (i : Fin d) t => p t i
      have htr : Measurable tr := measurable_pi_iff.mpr fun i => measurable_pi_iff.mpr fun t =>
        (measurable_pi_apply i).comp (measurable_pi_apply t)
      have he : (@Fin.cons n (fun _ : Fin (n + 1) => Vec d) y) ⁻¹' ((fun p : Fin (n + 1) → Vec d => fun i t => p t i) ⁻¹' univ.pi S) =
          tr ⁻¹' (univ.pi fun i => T i (y i)) := by
        ext p
        simp only [mem_preimage, mem_univ_pi, tr, T]
        refine forall_congr' fun i => ?_
        have hcons : (fun t => @Fin.cons n (fun _ : Fin (n + 1) => Vec d) y p t i) =
            @Fin.cons n (fun _ : Fin (n + 1) => ℝ) (y i) (fun t => p t i) := by
          funext t
          refine Fin.cases ?_ (fun _ => ?_) t <;> rfl
        rw [hcons]
      rw [he, ← Measure.map_apply htr (MeasurableSet.univ_pi fun i => hT i (y i))]
      have hi := ih times.relativeTail y
      rw [← FiniteOrderedTimes.relativeTail_rescale] at hi
      change ((Ptail y).map tr) _ = _
      rw [hi, Measure.pi_pi]
    have hEq : (fun y => finiteTimeKernel P times.relativeTail y
        ((@Fin.cons n (fun _ : Fin (n + 1) => Vec d) y) ⁻¹'
          ((fun p : Fin (n + 1) → Vec d => fun i t => p t i) ⁻¹' univ.pi S))) =
        fun y => ∏ i : Fin d, Htail (y i) (T i (y i)) := funext hInt
    rw [hEq]
    rw [lintegral_brownian_pi_prod _ _ hg]
    refine Finset.prod_congr rfl fun i _ => ?_
    have he := finiteTimeKernel_apply_succ heatSemigroup isConservative_heatSemigroup
      times' (x i) (S i) (hS i)
    rw [heatSemigroup_apply] at he
    exact he.symm

end SpontaneousStochasticity.Brown
