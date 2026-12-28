module

public import SpontaneousStochasticity.Gauge.Cutoff
public import SpontaneousStochasticity.Statements.Defs.ShellLaw
import SpontaneousStochasticity.Model.OmegaReg.BorelCantelli

/-! # The translation and sign laws on the regularity subtype -/

public section

namespace SpontaneousStochasticity.Cellprob

open Algsuperdiff.Frozen.Assumptions MeasureTheory Homogenization

private theorem regularSubspace_measurePreserving {d : ℕ} {gamma cstar : ℝ}
    (P : ProbabilityMeasure (ShellSequence d)) (hP : ShellLaw d gamma cstar P)
    {f : ShellSequence d → ShellSequence d} (hf : MeasurePreserving f P.toMeasure P.toMeasure)
    (g : OmegaReg d gamma → OmegaReg d gamma) (hg : ∀ j, (g j).1 = f j.1) :
    let mu : Measure (OmegaReg d gamma) := Measure.comap Subtype.val P.toMeasure
    MeasurePreserving g mu mu := by
  intro mu
  let v : OmegaReg d gamma → ShellSequence d := Subtype.val
  have hset := Model.omegaReg_measurableSet (d := d) gamma
  have hv : MeasurableEmbedding v := MeasurableEmbedding.subtype_coe hset
  have he : v ∘ g = f ∘ v := funext hg
  have hm : Measurable g := hv.measurable_comp_iff.1 (he ▸ hf.measurable.comp hv.measurable)
  have hmap : Measure.map v mu = P.toMeasure := by
    change Measure.map Subtype.val (Measure.comap Subtype.val P.toMeasure) = P.toMeasure
    rw [map_comap_subtype_coe hset]
    exact Measure.restrict_eq_self_of_ae_mem
      ((mem_ae_iff_prob_eq_one hset).2 (Model.omegaReg_measure_eq_one P hP))
  refine ⟨hm, ?_⟩
  have hmap' : Measure.map v (Measure.map g mu) = Measure.map v mu := by
    rw [Measure.map_map hv.measurable hm, he, ← Measure.map_map hf.measurable hv.measurable,
      hmap, hf.map_eq]
  exact (hv.comap_map _).symm.trans ((congrArg (Measure.comap v) hmap').trans (hv.comap_map _))

/-- Whole-sample sign reversal preserves the regular shell law. -/
theorem cellprob_measurePreserving_negateOmegaReg {d : ℕ} {gamma cstar : ℝ}
    (P : ProbabilityMeasure (ShellSequence d)) (hP : ShellLaw d gamma cstar P) :
    let mu : Measure (OmegaReg d gamma) := Measure.comap Subtype.val P.toMeasure
    MeasurePreserving Gauge.negateOmegaReg mu mu :=
  regularSubspace_measurePreserving P hP (Shell.measurePreserving_negate hP)
    Gauge.negateOmegaReg (fun _ => rfl)

/-- Translation preserves the regular shell law about any center. -/
theorem cellprob_measurePreserving_translateOmegaReg {d : ℕ} {gamma cstar : ℝ}
    (P : ProbabilityMeasure (ShellSequence d)) (hP : ShellLaw d gamma cstar P) (z : Vec d) :
    let mu : Measure (OmegaReg d gamma) := Measure.comap Subtype.val P.toMeasure
    MeasurePreserving (Gauge.translateOmegaReg z) mu mu :=
  regularSubspace_measurePreserving P hP (Shell.measurePreserving_translate hP z)
    (Gauge.translateOmegaReg z) (fun _ => rfl)

/-- The regularity subtype carries a probability law. -/
theorem cellprob_isProbabilityMeasure_regular {d : ℕ} {gamma cstar : ℝ}
    (P : ProbabilityMeasure (ShellSequence d)) (hP : ShellLaw d gamma cstar P) :
    IsProbabilityMeasure (Measure.comap (Subtype.val : OmegaReg d gamma → ShellSequence d)
      P.toMeasure) := by
  refine ⟨?_⟩
  rw [Measure.comap_apply Subtype.val Subtype.val_injective
    (fun s hs => (MeasurableEmbedding.subtype_coe (Model.omegaReg_measurableSet gamma)).measurableSet_image'
      hs) P.toMeasure MeasurableSet.univ, Set.image_univ, Subtype.range_coe]
  exact Model.omegaReg_measure_eq_one P hP

end SpontaneousStochasticity.Cellprob
