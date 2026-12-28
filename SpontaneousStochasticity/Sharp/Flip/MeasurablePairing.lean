module

public import SpontaneousStochasticity.Sharp.Interfaces
import SpontaneousStochasticity.Viscous.Assembly.PathLawMeasurable
import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.Probability.Kernel.MeasurableIntegral

/-! # Measurability of killed endpoint and occupation averages -/

public section

namespace SpontaneousStochasticity.Sharp.Flip

open Homogenization MeasureTheory MarkovProcess Set Viscous ProbabilityTheory Filter TopologicalSpace
open scoped ENNReal NNReal

noncomputable section

variable {d : ℕ}

private theorem measurable_live {γ : ℝ} (hd : 2 ≤ d) (hg : 0 < γ ∧ γ ≤ 1 / 32)
    (j : OmegaReg d γ) (ν : Ioi (0 : ℝ)) :
    @Measurable _ _ inferInstance (borel (PathLaw d)) (livePathLawFor hd hg j ν) := by
  have hm : Measurable (fun x : Vec d => (j,x)) := measurable_const.prodMk measurable_id
  exact (measurable_uncurry_viscousPathLaw hd hg ν).comp hm

/-- The expected value of a measurable path observable is measurable in the starting point. -/
theorem measurable_path_integral {γ : ℝ} (hd : 2 ≤ d) (hg : 0 < γ ∧ γ ≤ 1 / 32)
    (j : OmegaReg d γ) (ν : Ioi (0 : ℝ))
    {f : ContinuousPath (Vec d) → ℝ} (hf : Measurable f) :
    Measurable (fun x => ∫ w, f w ∂(livePathLawFor hd hg j ν x).toMeasure) := by
  let : MeasurableSpace (PathLaw d) := borel _
  let : BorelSpace (PathLaw d) := ⟨rfl⟩
  have hL : Measurable (fun x => (livePathLawFor hd hg j ν x).toMeasure) := by
    have hgen : (inferInstance : MeasurableSpace (ContinuousPath (Vec d))) =
        MeasurableSpace.generateFrom {s | IsOpen s} := BorelSpace.measurable_eq
    apply Measurable.measure_of_isPiSystem_of_isProbabilityMeasure hgen isPiSystem_isOpen
    intro G hG
    have hl : LowerSemicontinuous (fun P : PathLaw d => P.toMeasure G) :=
      lowerSemicontinuous_iff_le_liminf.mpr fun P =>
        ProbabilityMeasure.le_liminf_measure_open_of_tendsto tendsto_id hG
    exact hl.measurable.comp (measurable_live hd hg j ν)
  let K : Kernel (Vec d) (ContinuousPath (Vec d)) :=
    ⟨fun x => (livePathLawFor hd hg j ν x).toMeasure,
      hL⟩
  let : IsMarkovKernel K := ⟨fun x => (livePathLawFor hd hg j ν x).2⟩
  exact (hf.stronglyMeasurable.integral_kernel (κ := K)).measurable

/-- Killed expectations at fixed time are measurable in their initial point. -/
theorem killed_measurable {γ : ℝ} (hd : 2 ≤ d) (hg : 0 < γ ∧ γ ≤ 1 / 32)
    (j : OmegaReg d γ) (ν : Ioi (0 : ℝ)) {Q : Set (Vec d)} (hQ : IsOpen Q)
    (h : ℝ) {f : Vec d → ℝ} (hf : Measurable f) :
    Measurable (killed Q (livePathLawFor hd hg j ν) h f) := by
  let S : Set (ContinuousPath (Vec d)) := {w | ENNReal.ofReal h < ContinuousPath.exitTime Q w}
  have hS : MeasurableSet S := measurableSet_lt measurable_const
    (ContinuousPath.measurable_exitTime Q hQ)
  have he : killed Q (livePathLawFor hd hg j ν) h f =
      fun x => ∫ w, S.indicator (fun w : ContinuousPath (Vec d) => f (w h.toNNReal)) w
        ∂(livePathLawFor hd hg j ν x).toMeasure := by
    funext x
    rw [integral_indicator hS]
    rfl
  rw [he]
  exact measurable_path_integral hd hg j ν
    ((hf.comp (ContinuousPath.continuous_eval h.toNNReal).measurable).indicator hS)

/-- The occupation variable of a measurable datum is measurable. -/
theorem occupation_measurable {Q : Set (Vec d)} (hQ : IsOpen Q)
    (f : Vec d → ℝ) (hf : Measurable f) :
    Measurable (occupationIntegral Q 0 f) := by
  let S := {p : ContinuousPath (Vec d) × ℝ | 0 ≤ p.2 ∧
    ENNReal.ofReal p.2 < ContinuousPath.exitTime Q p.1}
  have hS : MeasurableSet S :=
    (measurableSet_le measurable_const measurable_snd).inter
      (measurableSet_lt (ENNReal.measurable_ofReal.comp measurable_snd)
        ((ContinuousPath.measurable_exitTime Q hQ).comp measurable_fst))
  have heval : Measurable (fun p : ContinuousPath (Vec d) × ℝ => p.1 (Real.toNNReal p.2)) :=
    ContinuousEval.continuous_eval.measurable.comp
      (measurable_fst.prodMk (measurable_real_toNNReal.comp measurable_snd))
  have hm := ((hf.comp heval).indicator hS).stronglyMeasurable.integral_prod_right' (ν := volume)
  have he : occupationIntegral Q 0 f = fun w => ∫ t : ℝ,
      S.indicator (fun p => f (p.1 (Real.toNNReal p.2))) (w,t) := by
    funext w
    have hw : MeasurableSet {t : ℝ | 0 ≤ t ∧ ENNReal.ofReal t < ContinuousPath.exitTime Q w} :=
      measurable_prodMk_left hS
    rw [occupationIntegral, ← integral_indicator hw]
    simp
    rfl
  rw [he]
  exact hm.measurable

/-- The spatial Green defect of a smooth test is measurable. -/
theorem defect_measurable {γ : ℝ} (hd : 2 ≤ d) (hg : 0 < γ ∧ γ ≤ 1 / 32)
    (j : OmegaReg d γ) (ν : Ioi (0 : ℝ)) {Q : Set (Vec d)} (hQ : IsOpen Q)
    (σ : ℝ) {f : Vec d → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f) :
    Measurable (defect Q (livePathLawFor hd hg j ν) σ f) := by
  unfold defect
  have hm : Measurable (fun y => -σ * euclideanCoordLaplacian f y) :=
    measurable_const.mul (contDiff_euclideanCoordLaplacian hf).continuous.measurable
  exact (measurable_path_integral hd hg j ν (occupation_measurable hQ _ hm)).sub
    hf.continuous.measurable

end

end SpontaneousStochasticity.Sharp.Flip
