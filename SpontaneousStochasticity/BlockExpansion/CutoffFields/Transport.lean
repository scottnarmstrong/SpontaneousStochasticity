module

public import SpontaneousStochasticity.BlockExpansion.Interfaces.Moments
public import SpontaneousStochasticity.CoarseObservables.Model
public import Algsuperdiff.Section3.Cutoff.CoefficientFamily
import Algsuperdiff.Section3.Cutoff.Symmetry
import SpontaneousStochasticity.Blocks.CutoffMoments
import SpontaneousStochasticity.Model.OmegaReg.BorelCantelli

/-! # Transport of cutoff moments to translated shell realizations -/

public section

namespace SpontaneousStochasticity.BlockExpansion.CutoffFields

open Homogenization Homogenization.Book.Ch02 MeasureTheory CoarseObservables
open Algsuperdiff.Section3 Algsuperdiff.Section3.Cutoff

variable {d : ℕ} {γ cstar : ℝ} {P : ProbabilityMeasure (ShellSequence d)}

private theorem centered_agrees (hP : ShellLaw d γ cstar P) (ν : Set.Ioi (0 : ℝ))
    (r : ℤ) (z : Vec d) (adj : Bool) (ω : CutoffSample d) (hω : ω.1 ∈ OmegaReg d γ) :
    TriadicCoeffFamily.AEEq (centeredFamily ν r z adj ω.1)
      (coefficientCutoffTriadicCoeffFamily (cutoffABKModel P hP ν) r
        (translateCutoffSample z (if adj then negateCutoffSample ω else ω))) := by
  let M := cutoffABKModel P hP ν
  let j : OmegaReg d γ := ⟨ω.1, hω⟩
  have hg : 0 < γ := M.shellPrefix.gamma_pos
  have he : Gauge.cutoffSampleOfOmegaReg hg j = ω := Subtype.ext rfl
  intro Q
  apply Filter.Eventually.of_forall
  intro x
  have hx := Blocks.retainedShellSum_eq_abk_cutoff hg j r (x + z)
  rw [he] at hx
  change _ = coefficientCutoff M.nu r
    (translateCutoffSample z (if adj then negateCutoffSample ω else ω)) x
  rw [coefficientCutoff_translateCutoffSample]
  change _ = coefficientCutoff M.nu r (if adj then negateCutoffSample ω else ω) (x + z)
  cases adj
  · change ν.1 • (1 : Mat d) + Blocks.retainedShellSum r ∅ ∅ j.1 (x + z) =
      ν.1 • (1 : Mat d) + cutoff r ω (x + z)
    rw [hx]
  · change ν.1 • (1 : Mat d) + (Blocks.retainedShellSum r ∅ ∅ j.1 (x + z)).transpose =
      ν.1 • (1 : Mat d) + cutoff r (negateCutoffSample ω) (x + z)
    rw [Blocks.retainedShellSum_skew, hx, cutoff_negateCutoffSample]
    rw [Algsuperdiff.Probability.negReg_apply]

/-- An observable invariant under almost everywhere equality of coefficients
inherits the same moment bound at every center and in either orientation. -/
theorem moment_centered (hP : ShellLaw d γ cstar P) (ν : Set.Ioi (0 : ℝ))
    (r : ℤ) (z : Vec d) (adj : Bool) (F : TriadicCoeffFamily d → ℝ)
    (hF : ∀ {a b}, TriadicCoeffFamily.AEEq a b → F a = F b)
    {p B : ℝ}
    (h : let M := cutoffABKModel P hP ν
         eLpNorm (fun ω => F (coefficientCutoffTriadicCoeffFamily M r ω))
           (ENNReal.ofReal p) (cutoffSampleLaw M).toMeasure ≤ ENNReal.ofReal B) :
    Moment P p B (fun ω => F (centeredFamily ν r z adj ω)) := by
  let M := cutoffABKModel P hP ν
  let μ := (cutoffSampleLaw M).toMeasure
  let T := translateCutoffSample z ∘ (if adj then negateCutoffSample else id)
  have ht : MeasurePreserving (translateCutoffSample z) μ μ :=
    ⟨measurable_translateCutoffSample _, map_translateCutoffSample_cutoffSampleLaw M z⟩
  have hT : MeasurePreserving T μ μ := by
    cases adj
    · exact ht.comp (MeasurePreserving.id μ)
    · exact ht.comp ⟨measurable_negateCutoffSample, map_negateCutoffSample_cutoffSampleLaw M⟩
  have hv : MeasurableEmbedding (Subtype.val : CutoffSample d → ShellSequence d) :=
    MeasurableEmbedding.subtype_coe (measurableSet_lowerTailGoodSet d)
  have hmap : Measure.map (Subtype.val : CutoffSample d → ShellSequence d) μ = P.toMeasure :=
    map_cutoffSampleLaw_val M
  have hreg : ∀ᵐ ω : CutoffSample d ∂μ, ω.1 ∈ OmegaReg d γ := by
    apply (ae_map_iff hv.measurable.aemeasurable (Model.omegaReg_measurableSet γ)).mp
    rw [hmap]
    exact (mem_ae_iff_prob_eq_one (Model.omegaReg_measurableSet γ)).mpr
      (Model.omegaReg_measure_eq_one P hP)
  let X := fun ω => F (coefficientCutoffTriadicCoeffFamily M r ω)
  have hm : MemLp X (ENNReal.ofReal p) μ := memLp_iff.mpr (h.trans_lt ENNReal.ofReal_lt_top)
  have he : (fun ω => F (centeredFamily ν r z adj ω)) ∘ Subtype.val =ᵐ[μ] X ∘ T := by
    filter_upwards [hreg] with ω hω
    apply hF
    simpa only [T, Function.comp_apply, ite_apply, id_eq] using centered_agrees hP ν r z adj ω hω
  unfold Moment
  rw [← hmap, hv.eLpNorm_map_measure, eLpNorm_congr_ae he,
    eLpNorm_comp_measurePreserving hm.aestronglyMeasurable hT]
  exact h

end SpontaneousStochasticity.BlockExpansion.CutoffFields
