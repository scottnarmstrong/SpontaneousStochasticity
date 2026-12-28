module

public import SpontaneousStochasticity.BlockExpansion.Interfaces.Local
import SpontaneousStochasticity.BlockExpansion.BelowCutoff.Holder
import SpontaneousStochasticity.BlockExpansion.BelowCutoff.Descent
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality

/-! # Stationary potentials below the cutoff -/

public section

namespace SpontaneousStochasticity.BlockExpansion

open MeasureTheory BelowCutoff

/-- Lemma 4.14. For either sign there is a continuous stationary potential
pinned at zero and measurable in the lower shells. Every such version has
uniformly bounded local size in the 32nd moment throughout the cutoff interval. -/
theorem belowCutoff (hs : stationaryGradientsStmt) (hf : cutoffFieldsStmt) : belowCutoffStmt := by
  intro d cstar hc hd R hR
  let : NeZero d := ⟨by omega⟩
  obtain ⟨B, g, hB, hg, hg32, hcap, HB⟩ := holder_and_existence hs hf hc hd hR
  obtain ⟨A, t, hA, ht, HA⟩ := energy_moment hs hc hd hR
  have hr := zero_lt_one.trans_le hR.choose_spec.choose_spec.choose_spec.2.2.1
  refine ⟨A + B, min g t, by positivity, by positivity, (min_le_left _ _).trans hg32,
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (min_le_left _ _)) hr.le).trans hcap, ?_⟩
  intro γ hγ hsmall P hP ν m r hm hw adj e he
  obtain ⟨hv, hH⟩ := HB hγ (le_min_iff.mp hsmall).1 hP ν m r hm hw adj e he
  refine ⟨hv, fun v hpin z => ?_⟩
  have hE := HA hγ (le_min_iff.mp hsmall).2 hP ν m r hm hw adj e z he
  have hV := hH v hpin z (effectiveDiffusivity P hP m ν)
  exact (eLpNorm_add_le (by norm_num : 1 ≤ ENNReal.ofReal 32)).trans
    ((add_le_add hE hV).trans_eq (ENNReal.ofReal_add hA.le hB.le).symm)

end SpontaneousStochasticity.BlockExpansion
