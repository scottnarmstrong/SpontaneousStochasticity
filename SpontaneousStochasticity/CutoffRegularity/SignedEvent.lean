module

public import SpontaneousStochasticity.CutoffRegularity.LiteralWindows
import SpontaneousStochasticity.CutoffRegularity.LiteralMeasurable

/-! # The common full-probability event for the signed cutoffs

Pull back the underlying events under translation and negation. This places
the sample quantifier before the equation data.
-/

public section

namespace SpontaneousStochasticity.CutoffRegularity

open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open Homogenization MeasureTheory

variable {d : ℕ} {gamma cstar : ℝ} {P : ProbabilityMeasure (ShellSequence d)}

/-- Both signed proofs hold on a common almost-sure subset of the
finite-depth event. -/
theorem ae_literalCutoffDepth_signed (hP : ShellLaw d gamma cstar P)
    (nu : {v : ℝ // 0 < v}) (C1 alpha : ℝ) (m : ℤ) (y : Vec d)
    (hE : P.toMeasure (literalCutoffDepthEvent hP nu C1 alpha m y) = 1)
    {p : Cutoff.CutoffSample d → Prop}
    (hp : ∀ᵐ ω ∂(Cutoff.cutoffSampleLaw (CoarseObservables.cutoffABKModel P hP nu)).toMeasure,
      p ω) :
    ∀ᵐ j ∂P.toMeasure, ∃ hj : j ∈ literalCutoffDepthEvent hP nu C1 alpha m y,
      ∀ sign : Bool,
        let j' := if sign then ShellField.translateSequence y j
          else ShellField.negateSequence (ShellField.translateSequence y j)
        p (Gauge.cutoffSampleOfOmegaReg (CoarseObservables.cutoffABKModel P hP nu).shellPrefix.gamma_pos
          ⟨j', literal_signed_translate_mem_omegaReg hP nu C1 alpha m y j hj sign⟩) := by
  let M := CoarseObservables.cutoffABKModel P hP nu
  let μ := (Cutoff.cutoffSampleLaw M).toMeasure
  have hm := mem_ae_iff_prob_eq_one (μ := P.toMeasure) (measurableSet_literalCutoffDepthEvent hP nu C1 alpha m y)
  have he : ∀ᵐ j ∂P.toMeasure, j ∈ literalCutoffDepthEvent hP nu C1 alpha m y := hm.2 hE
  have ht : MeasurePreserving (Cutoff.translateCutoffSample y) μ μ :=
    ⟨Cutoff.measurable_translateCutoffSample _, Cutoff.map_translateCutoffSample_cutoffSampleLaw M _⟩
  have hn : MeasurePreserving (Cutoff.negateCutoffSample (d := d)) μ μ :=
    ⟨Cutoff.measurable_negateCutoffSample, Cutoff.map_negateCutoffSample_cutoffSampleLaw M⟩
  have hmap : Measure.map (Subtype.val : Cutoff.CutoffSample d → ShellSequence d) μ =
      P.toMeasure := Cutoff.map_cutoffSampleLaw_val M
  rw [← hmap] at he ⊢
  let emb := MeasurableEmbedding.subtype_coe (Cutoff.measurableSet_lowerTailGoodSet d)
  apply emb.ae_map_iff.mpr
  filter_upwards [emb.ae_map_iff.mp he, ht.quasiMeasurePreserving.tendsto_ae.eventually hp,
    (hn.comp ht).quasiMeasurePreserving.tendsto_ae.eventually hp] with ω hω hplus hminus
  refine ⟨hω, fun sign => ?_⟩
  cases sign
  · have e : Gauge.cutoffSampleOfOmegaReg M.shellPrefix.gamma_pos
        ⟨ShellField.negateSequence (ShellField.translateSequence y ω.1),
          literal_signed_translate_mem_omegaReg hP nu C1 alpha m y ω.1 hω false⟩ =
        Cutoff.negateCutoffSample (Cutoff.translateCutoffSample y ω) := Subtype.ext rfl
    change p (Cutoff.negateCutoffSample (Cutoff.translateCutoffSample y ω)) at hminus
    simpa only [Bool.false_eq_true, ite_false, e] using hminus
  · have e : Gauge.cutoffSampleOfOmegaReg M.shellPrefix.gamma_pos
        ⟨ShellField.translateSequence y ω.1,
          literal_signed_translate_mem_omegaReg hP nu C1 alpha m y ω.1 hω true⟩ =
        Cutoff.translateCutoffSample y ω := Subtype.ext rfl
    change p (Cutoff.translateCutoffSample y ω) at hplus
    simpa only [ite_true, e] using hplus

end SpontaneousStochasticity.CutoffRegularity
