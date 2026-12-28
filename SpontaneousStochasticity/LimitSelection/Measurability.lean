module

public import SpontaneousStochasticity.Interfaces.Lpselect
import SpontaneousStochasticity.Viscous.Assembly.PathLawMeasurable
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric

/-! # Measurability of a weakly selected law -/

public section

namespace SpontaneousStochasticity.LimitSelection

open Filter Homogenization MeasureTheory Set
open scoped Topology

/-- A positive-viscosity sequence tending to zero converges in the filter used for selection. -/
theorem tendsto_selection_viscosity {ι : Type*} {l : Filter ι}
    {nu : ι → Ioi (0 : ℝ)} (h : Tendsto (fun n => (nu n : ℝ)) l (𝓝 0)) :
    Tendsto nu l (comap Subtype.val (𝓝[>] (0 : ℝ))) :=
  tendsto_comap_iff.mpr (tendsto_nhdsWithin_iff.mpr
    ⟨h, Eventually.of_forall fun n => (nu n).property⟩)

/-- The weak pointwise limit is jointly Borel on any subtype where the fixed-start
convergence holds, including the signed families on the selection event. -/
theorem measurable_selectedPathLaw {d : ℕ} (hd : 2 ≤ d) {gamma : ℝ}
    (hg : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32) {A : Set (ShellSequence d)}
    (hreg : A ⊆ OmegaReg d gamma) (neg : Bool) (L : A → Vec d → PathLaw d)
    (hL : ∀ j : A, let sample : OmegaReg d gamma := ⟨j.1, hreg j.2⟩
      Interfaces.Lpselect.isSelectedPathLaw hd hg
        (if neg then Gauge.negateOmegaReg sample else sample) (L j)) :
    @Measurable _ _ inferInstance (borel (PathLaw d)) (Function.uncurry L) := by
  let : MeasurableSpace (PathLaw d) := borel (PathLaw d)
  let : BorelSpace (PathLaw d) := ⟨rfl⟩
  let nu (n : ℕ) : Ioi (0 : ℝ) := ⟨((1 : ℝ) / 2) ^ n, by change 0 < ((1 : ℝ) / 2) ^ n; positivity⟩
  have hnu : Tendsto nu atTop (comap Subtype.val (𝓝[>] (0 : ℝ))) :=
    tendsto_selection_viscosity
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num))
  let signed (j : A) : OmegaReg d gamma :=
    let sample : OmegaReg d gamma := ⟨j.1, hreg j.2⟩
    if neg then Gauge.negateOmegaReg sample else sample
  have hsigned : Measurable signed := by
    apply Measurable.subtype_mk
    cases neg
    · exact measurable_subtype_coe
    · exact Algsuperdiff.Frozen.Assumptions.ShellField.measurable_negateSequence.comp measurable_subtype_coe
  refine measurable_of_tendsto_metrizable
    (f := fun n (p : A × Vec d) => Viscous.livePathLawFor hd hg (signed p.1) (nu n) p.2)
    (fun n => (Viscous.measurable_uncurry_viscousPathLaw hd hg (nu n)).comp
      ((hsigned.comp measurable_fst).prodMk measurable_snd))
    (tendsto_pi_nhds.2 fun p => ?_)
  exact ((hL p.1) p.2).comp hnu

/-- Joint weak-Borel measurability on the selection event.
The supplied pointwise convergence already provides the event's needed consequence. -/
theorem selectionMeasurabilityStmt_cond
    (h_selection : Interfaces.Gridselect.selectionSelectionEventStmt) :
    Interfaces.Lpselect.selectionMeasurabilityStmt := by
  have _ : Interfaces.Gridselect.selectionSelectionEventStmt := @h_selection
  intro d hd gamma hg P cc _ c _ _ A _ k _ sel hreg neg L hL
  exact measurable_selectedPathLaw hd hg hreg neg L hL

end SpontaneousStochasticity.LimitSelection
