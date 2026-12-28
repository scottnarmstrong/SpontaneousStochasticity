module

public import SpontaneousStochasticity.Statements.Defs.AnnealedPathLaw
import SpontaneousStochasticity.AnnealedMoments.Tail

/-! # Lower bounds obtained by averaging over a measurable shell event -/

@[expose] public section

namespace SpontaneousStochasticity.Deductions.Chain

open Homogenization MarkovProcess MeasureTheory Set
open scoped ENNReal

/-- The quenched lower bound on a measurable event is multiplied by its shell
probability when passing to the annealed law. -/
theorem average_lower {d : ℕ} (P : ProbabilityMeasure (ShellSequence d))
    {A : Set (ShellSequence d)} (hA : MeasurableSet A) (hfull : P.toMeasure A = 1)
    {L : A → Vec d → PathLaw d}
    (hL : @Measurable _ _ inferInstance (borel (PathLaw d)) (Function.uncurry L))
    {E : Set (ShellSequence d)} (hE : MeasurableSet E)
    {S : Set (ContinuousPath (Vec d))} (hS : MeasurableSet S) (p : ℝ≥0∞)
    (hp : ∀ j : A, j.1 ∈ E → p ≤ (L j 0).toMeasure S) :
    P.toMeasure E * p ≤ (annealedPathLaw P hA hfull L hL).toMeasure S := by
  let E' : Set A := ((↑) : A → ShellSequence d) ⁻¹' E
  let μ := P.toMeasure.comap ((↑) : A → ShellSequence d)
  have hE' : MeasurableSet E' := measurable_subtype_coe hE
  have hmass : μ E' = P.toMeasure E := by
    change P.toMeasure.comap ((↑) : A → ShellSequence d) E' = _
    rw [(MeasurableEmbedding.subtype_coe hA).comap_apply]
    have heq : ((↑) : A → ShellSequence d) '' E' = E ∩ A := by
      rw [Set.image_preimage_eq_inter_range, Subtype.range_coe]
    rw [heq, Set.inter_comm, Measure.measure_inter_eq_of_ae ((mem_ae_iff_prob_eq_one hA).mpr hfull)]
  let f : ContinuousPath (Vec d) → ℝ≥0∞ := S.indicator 1
  have hf : Measurable f := measurable_const.indicator hS
  calc
    _ = ∫⁻ j : A, E'.indicator (fun _ => p) j ∂μ := by
      rw [lintegral_indicator hE', lintegral_const, Measure.restrict_apply_univ, mul_comm, hmass]
    _ ≤ ∫⁻ j : A, (L j 0).toMeasure S ∂μ := by
      apply lintegral_mono
      intro j
      by_cases hj : j ∈ E'
      · rw [indicator_of_mem hj]
        exact hp j hj
      · rw [indicator_of_notMem hj]
        exact zero_le
    _ = ∫⁻ j : A, (∫⁻ w, f w ∂(L j 0).toMeasure) ∂μ :=
      lintegral_congr fun _ => (lintegral_indicator_one hS).symm
    _ = ∫⁻ w, f w ∂(annealedPathLaw P hA hfull L hL).toMeasure :=
      (AnnealedMoments.lintegral_annealedPathLaw P hA hfull hL hf).symm
    _ = _ := lintegral_indicator_one hS

end SpontaneousStochasticity.Deductions.Chain
