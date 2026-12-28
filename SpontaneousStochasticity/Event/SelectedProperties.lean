module

public import SpontaneousStochasticity.Interfaces.Event
import SpontaneousStochasticity.Event.Hull
import SpontaneousStochasticity.Closed.EventSupport
import SpontaneousStochasticity.Viscous.Tests.Uniqueness
import SpontaneousStochasticity.Viscous.Assembly.PathLawMeasurable
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable

/-! # Properties of the selected law on the final common event -/

public section

namespace SpontaneousStochasticity.Event

open Algsuperdiff.Frozen.Assumptions Filter Homogenization MeasureTheory Set
open Interfaces.Event Interfaces.Gridselect Interfaces.Lpselect Interfaces.Markov Interfaces.Tight
open scoped Topology

/-- Locally uniform convergence on the final event. -/
theorem mainUniformLPStmt_cond (h_compact : selectionCompactUniformStmt) : mainUniformLPStmt := by
  intro d hd gamma hg P cc hcc c hc hc₁ A hA k hk a occ hocc S D star hreg L hL j
  let sample : OmegaReg d gamma := ⟨j.1, hreg j.2⟩
  have hj := hocc (event_omegaStar_subset_occ gamma a occ S D j.2)
  exact (h_compact hd hg P cc hcc c hc hc₁ A hA k hk sample hj false (L j) (hL j)).2.2

/-- The conservative Feller family and locally uniform convergence on the final event. -/
theorem selectionIiStmt_cond (h_compact : selectionCompactUniformStmt)
    (h_feller : selectionFellerStmt) : selectionIiStmt := by
  intro d hd gamma hg P cc hcc c hc hc₁ A hA k hk a occ hocc S D star hreg L hL j
  let sample : OmegaReg d gamma := ⟨j.1, hreg j.2⟩
  have hj := hocc (event_omegaStar_subset_occ gamma a occ S D j.2)
  obtain ⟨hstart, hcontinuous, huniform⟩ :=
    h_compact hd hg P cc hcc c hc hc₁ A hA k hk sample hj false (L j) (hL j)
  exact ⟨hstart, hcontinuous, huniform,
    h_feller hd hg P cc hcc c hc hc₁ A hA k hk sample hj false (L j) (hL j)⟩

/-- The duality clause of the selection proposition on the final event,
assuming the selection duality statement. -/
theorem selectionIii_cond (h_duality : selectionDualityStmt) :
    introDualityLebesgueStmt := by
  intro d hd gamma hg P cc hcc c hc hc₁ A hA k hk a occ hocc S D star hreg hsign L hL j
  let sample : OmegaReg d gamma := ⟨j.1, hreg j.2⟩
  let j' : star := ⟨ShellField.negateSequence j.1, (hsign j.1).2 j.2⟩
  have hj := hocc (event_omegaStar_subset_occ gamma a occ S D j.2)
  exact (h_duality hd hg P cc hcc c hc hc₁ A hA k hk sample hj
    (L j) (L j') (hL j) (hL j')).1

/-- Lebesgue invariance and reversal for a stream and its negation. -/
theorem introDualityLebesgueStmt_cond (h_duality : selectionDualityStmt) :
    introDualityLebesgueStmt :=
  selectionIii_cond h_duality

private theorem event_measurable_selected_family {d : ℕ} (hd : 2 ≤ d) {gamma : ℝ}
    (hg : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32) {A : Set (ShellSequence d)}
    (hreg : A ⊆ OmegaReg d gamma) (neg : Bool) (L : A → Vec d → PathLaw d)
    (hL : ∀ j : A, let sample : OmegaReg d gamma := ⟨j.1, hreg j.2⟩
      isSelectedPathLaw hd hg (if neg then Gauge.negateOmegaReg sample else sample) (L j)) :
    @Measurable _ _ inferInstance (borel (PathLaw d)) (Function.uncurry L) := by
  let : MeasurableSpace (PathLaw d) := borel (PathLaw d)
  let : BorelSpace (PathLaw d) := ⟨rfl⟩
  let signed (j : A) : OmegaReg d gamma :=
    let sample : OmegaReg d gamma := ⟨j.1, hreg j.2⟩
    if neg then Gauge.negateOmegaReg sample else sample
  have hsigned : Measurable signed := by
    apply Measurable.subtype_mk
    cases neg
    · exact measurable_subtype_coe
    · exact ShellField.measurable_negateSequence.comp measurable_subtype_coe
  let nu (n : ℕ) : {v : ℝ // 0 < v} := ⟨((1 : ℝ) / 2) ^ n, by positivity⟩
  have hnu : Tendsto nu atTop (comap Subtype.val (𝓝[>] (0 : ℝ))) := by
    apply tendsto_comap_iff.mpr
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, Eventually.of_forall fun n => (nu n).2⟩
    exact tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  refine measurable_of_tendsto_metrizable
    (f := fun n (p : A × Vec d) => Viscous.livePathLawFor hd hg (signed p.1) (nu n) p.2)
    (fun n => (Viscous.measurable_uncurry_viscousPathLaw hd hg (nu n)).comp
      ((hsigned.comp measurable_fst).prodMk measurable_snd))
    (tendsto_pi_nhds.2 fun p => ((hL p.1) p.2).comp hnu)

/-- On the final event, the signed limit family is jointly weak-Borel measurable. -/
theorem selectionMeasurableStmt_cond : selectionMeasurableStmt := by
  intro d hd gamma a hg occ S D star hreg neg L hL
  exact event_measurable_selected_family hd hg hreg neg L hL

/-- The locally uniform Lévy–Prokhorov limit of a supplied viscous family
agrees at every start with the weak limit of the canonical viscous laws. -/
theorem event_selectedOnEvent_of_inviscid {d : ℕ} (hd : 2 ≤ d) {gamma : ℝ}
    (hg : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32) {P : ProbabilityMeasure (ShellSequence d)}
    {A : Set (ShellSequence d)} {hreg : A ⊆ OmegaReg d gamma} {L : A → Vec d → PathLaw d}
    {viscous : OmegaReg d gamma → {v : ℝ // 0 < v} → Vec d → PathLaw d}
    (hvis : ∀ j nu, IsViscousPathFamily hg j nu (viscous j nu))
    (hL : IsInviscidLimitFamily P viscous A hreg L) : selectedOnEvent hd hg hreg L := by
  intro j x
  let J : OmegaReg d gamma := ⟨j.1, hreg j.2⟩
  let : MetricSpace (MarkovProcess.ContinuousPath (Vec d)) :=
    TopologicalSpace.metrizableSpaceMetric _
  have hDist : Tendsto (fun nu => LevyProkhorov.ofMeasure (viscous J nu x))
      (comap Subtype.val (𝓝[>] (0 : ℝ))) (𝓝 (LevyProkhorov.ofMeasure (L j x))) := by
    refine Metric.tendsto_nhds.2 fun eps heps => ?_
    obtain ⟨delta, hdelta, h⟩ := hL.2.2.2 j {x} isCompact_singleton eps heps
    have hsmall : ∀ᶠ nu : ℝ in 𝓝[>] (0 : ℝ), nu < delta :=
      nhdsWithin_le_nhds (Iio_mem_nhds hdelta)
    filter_upwards [hsmall.comap
      (Subtype.val : {v : ℝ // 0 < v} → ℝ)] with nu hnu
    exact h nu hnu x (mem_singleton x)
  have hweak :=
    LevyProkhorov.continuous_toMeasure_probabilityMeasure.continuousAt.tendsto.comp hDist
  exact hweak.congr fun nu =>
    congrFun (Viscous.isViscousPathFamily_unique hd (hvis J nu)
      (Viscous.livePathLawFor_isViscousPathFamily hd hg J nu)) x

/-- Two families selected by the same viscous laws coincide at every sample
in their intersection and at every starting point. -/
theorem event_selectedOnEvent_agree {d : ℕ} (hd : 2 ≤ d) {gamma : ℝ}
    (hg : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32) {A B : Set (ShellSequence d)}
    {hA : A ⊆ OmegaReg d gamma} {hB : B ⊆ OmegaReg d gamma}
    {L : A → Vec d → PathLaw d} {L' : B → Vec d → PathLaw d}
    (hL : selectedOnEvent hd hg hA L) (hL' : selectedOnEvent hd hg hB L')
    {j : ShellSequence d} (hj : j ∈ A) (hj' : j ∈ B) (x : Vec d) :
    L ⟨j, hj⟩ x = L' ⟨j, hj'⟩ x := by
  have : (comap (Subtype.val : {v : ℝ // 0 < v} → ℝ) (𝓝[>] (0 : ℝ))).NeBot :=
    Closed.closedCube_positiveViscosity_neBot
  exact tendsto_nhds_unique (hL ⟨j, hj⟩ x) (hL' ⟨j, hj'⟩ x)

/-- An arbitrary supplied inviscid family is jointly weak-Borel on its entire carrier
if its positive-viscosity laws satisfy the viscous characterization. -/
theorem event_measurable_inviscid_family {d : ℕ} (hd : 2 ≤ d) {gamma : ℝ}
    (hg : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32) {P : ProbabilityMeasure (ShellSequence d)}
    {A : Set (ShellSequence d)} {hreg : A ⊆ OmegaReg d gamma} {L : A → Vec d → PathLaw d}
    {viscous : OmegaReg d gamma → {v : ℝ // 0 < v} → Vec d → PathLaw d}
    (hvis : ∀ j nu, IsViscousPathFamily hg j nu (viscous j nu))
    (hL : IsInviscidLimitFamily P viscous A hreg L) :
    @Measurable _ _ inferInstance (borel (PathLaw d)) (Function.uncurry L) :=
  event_measurable_selected_family hd hg hreg false L
    (event_selectedOnEvent_of_inviscid hd hg hvis hL)

end SpontaneousStochasticity.Event
