module

public import SpontaneousStochasticity.Statements.Defs.PathLaw
public import SpontaneousStochasticity.Statements.Defs.ShellSequence
public import Mathlib.MeasureTheory.Measure.GiryMonad
public import Mathlib.MeasureTheory.Measure.Portmanteau

/-! # Stream-averaged path law -/

public section

set_option autoImplicit false

namespace SpontaneousStochasticity

open Homogenization MarkovProcess MeasureTheory

/-- Average the path law started at zero over the full-measure shell subtype. -/
@[expose] noncomputable def annealedPathLaw {d : ℕ}
    (P : ProbabilityMeasure (ShellSequence d)) {A : Set (ShellSequence d)}
    (hA : MeasurableSet A) (hfull : P.toMeasure A = 1)
    (L : A → Vec d → PathLaw d)
    (hL : @Measurable _ _ inferInstance (borel (PathLaw d)) (Function.uncurry L)) :
    PathLaw d := by
  let mu := P.toMeasure.comap ((↑) : A → ShellSequence d)
  let f := fun j : A => (L j 0).toMeasure
  have hf : Measurable f := by
    let : ∀ j, IsProbabilityMeasure (f j) := fun j => (L j 0).2
    refine Measurable.measure_of_isPiSystem_of_isProbabilityMeasure
      (BorelSpace.measurable_eq (α := ContinuousPath (Vec d))) isPiSystem_isOpen ?_
    intro U hU
    have hEval : @Measurable _ _ (borel (PathLaw d)) inferInstance
        (fun mu : PathLaw d => mu.toMeasure U) := by
      let : MeasurableSpace (PathLaw d) := borel (PathLaw d)
      let : BorelSpace (PathLaw d) := ⟨rfl⟩
      apply LowerSemicontinuous.measurable
      apply lowerSemicontinuous_iff_le_liminf.mpr
      intro mu
      exact ProbabilityMeasure.le_liminf_measure_open_of_tendsto
        (show Filter.Tendsto id (nhds mu) (nhds mu) from Filter.tendsto_id) hU
    exact hEval.comp (hL.comp (measurable_id.prodMk measurable_const))
  refine ⟨mu.bind f, ⟨?_⟩⟩
  rw [Measure.bind_apply MeasurableSet.univ hf.aemeasurable]
  simp only [f, measure_univ, lintegral_const, one_mul]
  change P.toMeasure.comap ((↑) : A → ShellSequence d) Set.univ = 1
  simpa only [(MeasurableEmbedding.subtype_coe hA).comap_apply, Set.image_univ,
    Subtype.range_coe] using hfull

end SpontaneousStochasticity
