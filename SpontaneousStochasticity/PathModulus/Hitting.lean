module

public import SpontaneousStochasticity.Statements.Defs.PathLaw
public import MarkovProcess.Path.ExitTime
import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.Topology.Maps.Proper.Basic
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Semicontinuity.Basic

/-! # Closed finite-horizon point-hitting events -/

public section

namespace SpontaneousStochasticity.PathModulus

open Homogenization MarkovProcess MeasureTheory Set
open scoped ENNReal NNReal Topology

/-- The first hit of a point is a stopping time of the raw path filtration. -/
theorem pointHit_isStoppingTime {d : ℕ} (y : Vec d) :
    IsStoppingTime ContinuousPath.canonicalFiltration
      (ContinuousPath.exitTimeTop ({y}ᶜ : Set (Vec d))) :=
  ContinuousPath.isStoppingTime_exitTime _ isClosed_singleton.isOpen_compl

/-- Hitting a closed set within a compact time window is closed in the path topology. -/
theorem pathHitsSetBy_isClosed {d : ℕ} (T : ℝ≥0) {F : Set (Vec d)} (hF : IsClosed F) :
    IsClosed (ContinuousPath.hitsSetBy T F) := by
  let : CompactSpace (Iic T) := isCompact_iff_compactSpace.mp (by
    rw [← Icc_bot]; exact isCompact_Icc)
  let f (p : Iic T × ContinuousPath (Vec d)) : Vec d := p.2 p.1.1
  have hf : Continuous f :=
    continuous_eval.comp (continuous_snd.prodMk
      (continuous_subtype_val.comp continuous_fst))
  have hclosed := isClosedMap_snd_of_compactSpace (f ⁻¹' F) (hF.preimage hf)
  have heq : Prod.snd '' (f ⁻¹' F) = ContinuousPath.hitsSetBy T F := by
    ext w
    constructor
    · rintro ⟨⟨t, _⟩, ht, rfl⟩
      exact ⟨t, ht⟩
    · rintro ⟨t, ht⟩
      exact ⟨(t, w), ht, rfl⟩
  exact heq ▸ hclosed

/-- Portmanteau gives upper semicontinuity of the finite-horizon hitting probability. -/
theorem pathHitsSetBy_upperSemicontinuous {d : ℕ} {L : Vec d → PathLaw d}
    (hL : Continuous L) (T : ℝ≥0) {F : Set (Vec d)} (hF : IsClosed F) :
    UpperSemicontinuous (fun x => (L x).toMeasure (ContinuousPath.hitsSetBy T F)) :=
  upperSemicontinuous_iff_limsup_le.mpr fun x =>
    ProbabilityMeasure.limsup_measure_closed_le_of_tendsto
      (hL.continuousAt (x := x)) (pathHitsSetBy_isClosed T hF)

/-- The finite-horizon hitting probability is Borel in the starting point. -/
theorem pathHitsSetBy_measurable_prob {d : ℕ} {L : Vec d → PathLaw d}
    (hL : Continuous L) (T : ℝ≥0) {F : Set (Vec d)} (hF : IsClosed F) :
    Measurable (fun x => (L x).toMeasure (ContinuousPath.hitsSetBy T F)) :=
  (pathHitsSetBy_upperSemicontinuous hL T hF).measurable

end SpontaneousStochasticity.PathModulus
