module

public import SpontaneousStochasticity.Interfaces.Scalar
public import Mathlib.Topology.ContinuousMap.CompactlySupported
import Mathlib.MeasureTheory.Function.ContinuousMapDense

/-! # Compactly supported continuous data in the whole-space scalar space -/

public section

namespace SpontaneousStochasticity.Deductions.Compact

open Homogenization MeasureTheory Set
open scoped ENNReal

/-- The classes with a compactly supported continuous representative are dense. -/
theorem continuous_compact_data_dense (d : ℕ) :
    Dense {f : ScalarL2 (Set.univ : Set (Vec d)) |
      ∃ g : CompactlySupportedContinuousMap (Vec d) ℝ, (⇑g) =ᵐ[volume] f} := by
  intro f
  rw [Metric.mem_closure_iff]
  intro ε hε
  have hδ : 0 < ε / 2 := by positivity
  obtain ⟨g, hgSupp, hclose, hgCont, hgMem⟩ :=
    (Lp.memLp f).exists_hasCompactSupport_eLpNorm_sub_le
      (by norm_num : (2 : ℝ≥0∞) ≠ ∞) (ne_of_gt (ENNReal.ofReal_pos.mpr hδ))
  let u := hgMem.toLp g
  refine ⟨u, ⟨⟨⟨g, hgCont⟩, hgSupp⟩, ?_⟩, ?_⟩
  · change g =ᵐ[volume] u
    simpa only [Measure.restrict_univ] using hgMem.coeFn_toLp.symm
  · have hd : dist f u ≤ ε / 2 := by
      rw [dist_eq_norm, Lp.norm_def,
        eLpNorm_congr_ae ((Lp.coeFn_sub f u).trans (Filter.EventuallyEq.rfl.sub hgMem.coeFn_toLp))]
      exact ENNReal.toReal_le_of_le_ofReal hδ.le hclose
    exact hd.trans_lt (half_lt_self hε)

end SpontaneousStochasticity.Deductions.Compact
