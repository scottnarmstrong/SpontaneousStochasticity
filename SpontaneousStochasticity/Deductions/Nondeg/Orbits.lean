module

public import SpontaneousStochasticity.Deductions.Nondeg.Action
public import Algsuperdiff.Probability.StationaryValueProjection
import SpontaneousStochasticity.Shell.SampleSpace
import Algsuperdiff.Assumptions.ShellField.TranslationAction
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousCompMeasurePreserving
import Mathlib.MeasureTheory.Function.FactorsThrough
import Mathlib.MeasureTheory.Measure.RegularityCompacts
import Mathlib.Topology.UniformSpace.CompactConvergence
import Mathlib.Topology.ContinuousMap.SecondCountableSpace

/-! # Strong continuity on the regular zero shell

The value path carries the continuous action. Pulling back along the two
factor maps gives continuity even on the purely measurable field carrier.
-/

public section

namespace SpontaneousStochasticity.Deductions.Nondeg

open Homogenization MeasureTheory Algsuperdiff.Frozen.Assumptions ShellField
  Algsuperdiff.Probability.Stationary
open scoped ENNReal Matrix.Norms.Elementwise

variable {d : ℕ}

private theorem pathContinuous (ν : Measure (ShellField d)) [IsProbabilityMeasure ν]
    (hs : ∀ z, Measure.map (translate z) ν = ν) (f : Lp ℂ 2 ν) :
    Continuous fun z : Vec d => Lp.compMeasurePreserving (translate z)
      (show MeasurePreserving _ ν ν from ⟨measurable_translate z, hs z⟩) f := by
  let : SecondCountableTopology (Mat d) :=
    inferInstanceAs (SecondCountableTopology (Fin d → Fin d → ℝ))
  let : CompleteSpace (Mat d) := inferInstanceAs (CompleteSpace (Fin d → Fin d → ℝ))
  have : Filter.IsCountablyGenerated (uniformity (Mat d)) :=
    inferInstanceAs (Filter.IsCountablyGenerated (uniformity (Fin d → Fin d → ℝ)))
  let ρ := ν.map valuePath
  have hp : MeasurePreserving valuePath ν ρ := ⟨measurable_valuePath, rfl⟩
  have ht (z : Vec d) : MeasurePreserving (translateValue z) ρ ρ := by
    refine ⟨(ShellField.continuous_const_vadd z).measurable, ?_⟩
    change Measure.map (translateValue z) (Measure.map valuePath ν) = Measure.map valuePath ν
    rw [Measure.map_map (show Measurable (translateValue z) from (ShellField.continuous_const_vadd z).measurable) measurable_valuePath,
      show translateValue z ∘ valuePath = valuePath ∘ translate z from
        funext fun j => (valuePath_translate z j).symm,
      ← Measure.map_map measurable_valuePath (measurable_translate z), hs]
  have hm : Measurable[MeasurableSpace.comap valuePath inferInstance] (⇑f) := by
    have hh : @MeasurableSpace.comap _ _ valuePath inferInstance =
        (inferInstance : MeasurableSpace (ShellField d)) := by
      apply le_antisymm measurable_valuePath.comap_le
      change Measurable[MeasurableSpace.comap valuePath inferInstance] (id : ShellField d → ShellField d)
      let : MeasurableSpace (ShellField d) := MeasurableSpace.comap valuePath inferInstance
      apply (Shell.measurable_shellField_iff_eval (f := @id (ShellField d))).mpr
      intro x
      exact (continuous_eval_const x).measurable.comp (comap_measurable valuePath)
    rw [hh]
    exact (Lp.stronglyMeasurable f).measurable
  obtain ⟨g, hg, he⟩ := hm.exists_eq_measurable_comp
  have hg₂ : MemLp g 2 ρ := (memLp_map_measure_iff hg.aestronglyMeasurable measurable_valuePath.aemeasurable).mpr
    (by rw [← he]; exact Lp.memLp f)
  let v := hg₂.toLp g
  have hc : Continuous (fun z : Vec d => Lp.compMeasurePreserving (translateValue z) (ht z) v) := by
    let T (z : Vec d) : C(C(Vec d, Mat d), C(Vec d, Mat d)) :=
      ⟨translateValue z, ShellField.continuous_const_vadd z⟩
    have hT : Continuous T :=
      ContinuousMap.continuous_of_continuous_uncurry T continuous_translateValue_joint
    exact (continuous_const (y := v)).compMeasurePreservingLp hT ht (by norm_num)
  have heq : f = Lp.compMeasurePreserving valuePath hp v := by
    apply Lp.ext
    rw [show (⇑f) = g ∘ valuePath from he]
    exact ((Lp.coeFn_compMeasurePreserving v hp).trans
      (hp.quasiMeasurePreserving.ae_eq_comp hg₂.coeFn_toLp)).symm
  refine ((Lp.isometry_compMeasurePreserving hp).continuous.comp hc).congr ?_
  intro z
  rw [heq, Function.comp_apply, ← Lp.compMeasurePreserving_comp_apply,
    ← Lp.compMeasurePreserving_comp_apply]
  rfl

/-- Under J1, the measurable regular shell has strongly continuous L² shifts. -/
theorem regOrbits {P : ProbabilityMeasure (ℤ → ShellField d)}
    (h : ShellLawJ1 d P)
    [VAddInvariantMeasure (Vec d) (RegCoeffField d) (zeroShellRegLaw P).toMeasure] :
    ContinuousOrbits d (zeroShellRegLaw P).toMeasure := by
  let ν := (zeroShellLaw P).toMeasure
  let μ := (zeroShellRegLaw P).toMeasure
  have hp : MeasurePreserving forgetShell ν μ :=
    ⟨measurable_forgetShell, (zeroShellRegLaw_toMeasure_eq_map_forgetShell P).symm⟩
  constructor
  intro f
  apply (Lp.isometry_compMeasurePreserving hp).isEmbedding.isInducing.continuous_iff.mpr
  refine (pathContinuous ν h.stationary (Lp.compMeasurePreserving _ hp f)).congr ?_
  intro z
  let hz := measurePreserving_const_vadd (μ := μ) z
  have ht : MeasurePreserving (translate z) ν ν := ⟨measurable_translate z, h.stationary z⟩
  change Lp.compMeasurePreserving _ ht (Lp.compMeasurePreserving _ hp f) =
    Lp.compMeasurePreserving _ hp (Lp.compMeasurePreserving _ hz f)
  rw [← Lp.compMeasurePreserving_comp_apply, ← Lp.compMeasurePreserving_comp_apply]
  have he : forgetShell ∘ translate z = (fun ω : RegCoeffField d => z +ᵥ ω) ∘ forgetShell :=
    funext fun j => (forgetShell_translateReg z j).symm
  congr

end SpontaneousStochasticity.Deductions.Nondeg
