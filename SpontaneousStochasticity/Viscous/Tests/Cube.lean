module

public import SpontaneousStochasticity.Viscous.Exist.Representative
public import SpontaneousStochasticity.Viscous.Exist.Occupation
public import SpontaneousStochasticity.Statements.Defs.IsViscousPathFamily
import Mathlib.Topology.Algebra.Indicator
import Mathlib.Topology.TietzeExtension

/-! # Cube iterates and the one-step occupation identity for competitors -/

public section

namespace SpontaneousStochasticity.Viscous

open Homogenization MarkovProcess MarkovProcess.Semigroup MeasureTheory Set
open scoped BoundedContinuousFunction

noncomputable section

variable {d : ℕ}

/-- A continuous ambient function is bounded when restricted to a bounded cube. -/
@[expose] def restrictCubeContinuous (z : Vec d) (r : ℝ) (v : C(Vec d, ℝ)) :
    openCube z r →ᵇ ℝ :=
  letI : CompactSpace (closure (openCube z r)) :=
    isCompact_iff_compactSpace.mp
      (viscousCube_domain z r).isBoundedDomain.isBounded.isCompact_closure
  (BoundedContinuousFunction.mkOfCompact
    (v.comp ⟨Subtype.val, continuous_subtype_val⟩)).compContinuous
      ⟨fun x ↦ ⟨x, subset_closure x.property⟩, continuous_subtype_val.subtype_mk _⟩

variable [NeZero d] {gamma : ℝ} {hgamma : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32}
  {j : OmegaReg d gamma} {nu : {v : ℝ // 0 < v}} (hd : 2 ≤ d)

/-- Iterate the continuous zero-boundary representatives in list order.
The continuation serves as a bounded continuous multiplier on the cube. -/
@[expose] def viscousCubeIterate (hg : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32)
    (sample : OmegaReg d gamma) (viscosity : {v : ℝ // 0 < v})
    (z : Vec d) {r : ℝ} (hr : 0 < r) :
    List (PositiveShift × (openCube z r →ᵇ ℝ)) → C(Vec d, ℝ)
  | [] => ContinuousMap.const _ 1
  | (lam, f) :: rest =>
    let g := f * restrictCubeContinuous z r (viscousCubeIterate hg sample viscosity z hr rest)
    viscousCubeRep hg sample viscosity hd z hr lam lam.property.le
      (extendCubeDatum (openCube z r) g) (measurable_extendCubeDatum z r g)
      (abs_extendCubeDatum_le_norm z r g)

/-- The characterization identifies the one-step representative for any
competitor obeying it. -/
theorem viscousCubeRep_eq_competitor_occupation {L : Vec d → PathLaw d}
    (hL : IsViscousPathFamily hgamma j nu L) (z : Vec d) {r : ℝ} (hr : 0 < r)
    (lam : ℝ) (hlam : 0 ≤ lam) (f : openCube z r →ᵇ ℝ)
    {x : Vec d} (hx : x ∈ openCube z r) :
    viscousCubeRep hgamma j nu hd z hr lam hlam (extendCubeDatum (openCube z r) f)
      (measurable_extendCubeDatum z r f) (abs_extendCubeDatum_le_norm z r f) x =
      ∫ w, cubeOccupation (openCube z r) lam f w ∂(L x).toMeasure := by
  classical
  let Q := openCube z r
  have hQ : IsOpen Q := (viscousCube_domain z r).isOpen
  obtain ⟨u, v, hv₀, hae, hweak, hocc⟩ := (hL.2 z r hr).2 lam hlam f
  obtain ⟨e, he⟩ := ContinuousMap.exists_restrict_eq (s := closure Q) isClosed_closure v
  have heval (y : Vec d) (hy : y ∈ closure Q) : e y = v ⟨y, hy⟩ :=
    DFunLike.congr_fun he ⟨y, hy⟩
  let w : C(Vec d, ℝ) := ⟨Q.indicator e, by
    refine continuous_indicator ?_ e.continuous.continuousOn
    intro y hy
    exact (heval y hy.1).trans (hv₀ ⟨y, hy.1⟩ (by
      change y ∉ Q
      rw [frontier, hQ.interior_eq] at hy
      exact hy.2))⟩
  have hw (y : Vec d) (hy : y ∈ Q) : w y = v ⟨y, subset_closure hy⟩ :=
    (indicator_of_mem hy (⇑e)).trans (heval y (subset_closure hy))
  have hs : w = viscousCubeRep hgamma j nu hd z hr lam hlam (extendCubeDatum Q f)
      (measurable_extendCubeDatum z r f) (abs_extendCubeDatum_le_norm z r f) := by
    apply (existsUnique_viscousCubeRep hgamma j nu hd z hr lam hlam _
      (measurable_extendCubeDatum z r f) (abs_extendCubeDatum_le_norm z r f)).unique
    · refine ⟨fun y hy ↦ indicator_of_notMem hy _, u, ?_, ?_⟩
      · filter_upwards [hae, ae_restrict_mem (μ := volume) hQ.measurableSet] with y hy hyQ
        exact (hy (subset_closure hyQ)).trans (hw y hyQ).symm
      · rw [funext (viscousAnalyticData_a hgamma j nu hd)]
        simpa only [extendCubeDatum_apply] using hweak
    · exact viscousCubeRep_spec hgamma j nu hd z hr lam hlam _ _ _
  rw [← hs, hw x hx]
  simpa only [occupationIntegral, extendCubeDatum_apply] using hocc x hx

end

end SpontaneousStochasticity.Viscous
