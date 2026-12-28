module

public import SpontaneousStochasticity.Statements.Defs.IsInviscidLimitFamily
public import SpontaneousStochasticity.LimitSelection.Measurability
import SpontaneousStochasticity.Viscous.Tests.Uniqueness
import SpontaneousStochasticity.Closed.EventSupport

/-! # Weak convergence and measurability on a supplied inviscid locus -/

public section

namespace SpontaneousStochasticity.LimitSelection

open Filter Homogenization MarkovProcess MeasureTheory Set TopologicalSpace
open scoped Topology

variable {d : ℕ} (hd : 2 ≤ d) {gamma : ℝ} (hg : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32)
  {P : ProbabilityMeasure (ShellSequence d)}
  {viscous : OmegaReg d gamma → Ioi (0 : ℝ) → Vec d → PathLaw d}
  {A : Set (ShellSequence d)} {hreg : A ⊆ OmegaReg d gamma} {L : A → Vec d → PathLaw d}

/-- At every sample of a supplied inviscid locus, positive-viscosity uniqueness
and the Lévy–Prokhorov bound give the fixed-start weak limit. -/
theorem isSelectedPathLaw_of_isInviscidLimitFamily
    (hviscous : ∀ j nu, IsViscousPathFamily hg j nu (viscous j nu))
    (hL : IsInviscidLimitFamily P viscous A hreg L) (j : A) :
    Interfaces.Lpselect.isSelectedPathLaw hd hg ⟨j.1, hreg j.2⟩ (L j) := by
  let : MetricSpace (ContinuousPath (Vec d)) := metrizableSpaceMetric _
  let e := LevyProkhorov.probabilityMeasureHomeomorph (Ω := ContinuousPath (Vec d))
  let s : OmegaReg d gamma := ⟨j.1, hreg j.2⟩
  have he (nu : Ioi (0 : ℝ)) : viscous s nu = Viscous.livePathLawFor hd hg s nu :=
    Viscous.isViscousPathFamily_unique hd (hviscous s nu)
      (Viscous.livePathLawFor_isViscousPathFamily hd hg s nu)
  intro x
  apply e.isInducing.tendsto_nhds_iff.mpr
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨δ, hδ, hlt⟩ := hL.2.2.2 j {x} isCompact_singleton ε hε
  have hsmall : ∀ᶠ nu : Ioi (0 : ℝ) in comap Subtype.val (𝓝[>] (0 : ℝ)), (nu : ℝ) < δ :=
    preimage_mem_comap (mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hδ))
  filter_upwards [hsmall] with nu hnu
  change levyProkhorovDist (Viscous.livePathLawFor hd hg s nu x).toMeasure (L j x).toMeasure < ε
  rw [← he nu]
  exact hlt nu hnu x (mem_singleton x)

include hd in
/-- A supplied inviscid law is weak-Borel jointly in the sample and start on all
of its locus. -/
theorem measurable_isInviscidLimitFamily
    (hviscous : ∀ j nu, IsViscousPathFamily hg j nu (viscous j nu))
    (hL : IsInviscidLimitFamily P viscous A hreg L) :
    @Measurable _ _ inferInstance (borel (PathLaw d)) (Function.uncurry L) := by
  apply measurable_selectedPathLaw hd hg hreg false L
  exact isSelectedPathLaw_of_isInviscidLimitFamily hd hg hviscous hL

/-- On the overlap of a supplied inviscid locus and any selection locus, the
two laws agree at every start. -/
theorem isInviscidLimitFamily_eq_selectedPathLaw
    (hviscous : ∀ j nu, IsViscousPathFamily hg j nu (viscous j nu))
    (hL : IsInviscidLimitFamily P viscous A hreg L) (j : A)
    {Q : Vec d → PathLaw d}
    (hQ : Interfaces.Lpselect.isSelectedPathLaw hd hg ⟨j.1, hreg j.2⟩ Q) :
    L j = Q := by
  exact funext fun x => tendsto_nhds_unique' Closed.closedCube_positiveViscosity_neBot
    (isSelectedPathLaw_of_isInviscidLimitFamily hd hg hviscous hL j x) (hQ x)

end SpontaneousStochasticity.LimitSelection
