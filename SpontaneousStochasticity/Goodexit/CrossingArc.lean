module

public import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Order.Compact

/-!
# The arc between two intermediate radii

Choose the first visit to the larger intermediate radius and the last visit
to the smaller one before that. The radial coordinate stays in the closed
interval between those radii throughout the resulting arc.
-/

public section

namespace SpontaneousStochasticity.Goodexit

open Set

/-- The subarc from the last crossing of the inner level before the first
crossing of the outer level, including both level crossings. -/
theorem exit_exists_crossing_arc {f : ℝ → ℝ} (hf : Continuous f)
    {s t a b : ℝ} (hst : s ≤ t) (ha : f s ≤ a) (hab : a ≤ b) (hb : b ≤ f t) :
    ∃ u v : ℝ, s ≤ u ∧ u ≤ v ∧ v ≤ t ∧ f u = a ∧ f v = b ∧
      ∀ w ∈ Icc u v, f w ∈ Icc a b := by
  let upper := Icc s t ∩ f ⁻¹' {b}
  have hub : upper.Nonempty := by
    obtain ⟨v, hv, he⟩ :=
      intermediate_value_Icc hst hf.continuousOn ⟨ha.trans hab, hb⟩
    exact ⟨v, hv, he⟩
  have hc : IsCompact upper := isCompact_Icc.inter_right (isClosed_singleton.preimage hf)
  obtain ⟨v, hv, hfirst⟩ := hc.exists_isLeast hub
  have hvs : s ≤ v := hv.1.1
  have hvt : v ≤ t := hv.1.2
  have hvb : f v = b := hv.2
  let lower := Icc s v ∩ f ⁻¹' {a}
  have hlu : lower.Nonempty := by
    obtain ⟨u, hu, he⟩ :=
      intermediate_value_Icc hvs hf.continuousOn ⟨ha, hvb.symm ▸ hab⟩
    exact ⟨u, hu, he⟩
  have hlc : IsCompact lower := isCompact_Icc.inter_right (isClosed_singleton.preimage hf)
  obtain ⟨u, hu, hlast⟩ := hlc.exists_isGreatest hlu
  have hus : s ≤ u := hu.1.1
  have huv : u ≤ v := hu.1.2
  have hua : f u = a := hu.2
  refine ⟨u, v, hus, huv, hvt, hua, hvb, fun w hw => ⟨?_, ?_⟩⟩
  · by_contra! hwa
    obtain ⟨w', hw', he⟩ := intermediate_value_Icc hw.2 hf.continuousOn
      ⟨hwa.le, hvb.symm ▸ hab⟩
    have hwu : w' ≤ u := hlast ⟨⟨hus.trans (hw.1.trans hw'.1), hw'.2⟩, he⟩
    have heq : w' = w := le_antisymm (hwu.trans hw.1) hw'.1
    exact hwa.ne (heq ▸ he)
  · by_contra! hbw
    obtain ⟨w', hw', he⟩ := intermediate_value_Icc (hus.trans hw.1) hf.continuousOn
      ⟨ha.trans hab, hbw.le⟩
    have hvw : v ≤ w' := hfirst ⟨⟨hw'.1, hw'.2.trans (hw.2.trans hvt)⟩, he⟩
    have heq : w' = w := le_antisymm hw'.2 (hw.2.trans hvw)
    exact hbw.ne (heq ▸ he).symm

end SpontaneousStochasticity.Goodexit
