module

public import SpontaneousStochasticity.Deductions.InterfacesSelection
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.Topology.UniformSpace.HeineCantor

/-! # The modulus estimate on a compact strip of positive viscosities -/

public section

namespace SpontaneousStochasticity.Deductions.Tightness

open Filter Homogenization MarkovProcess MeasureTheory PathResults Set Viscous
open Interfaces.Tight
open SpontaneousStochasticity.Classical (pathModulus)
open scoped ENNReal NNReal Topology

private theorem increments_bdd {d : ℕ} (w : ContinuousPath (Vec d)) (T δ : ℝ≥0) :
    BddAbove {r | ∃ s t : ℝ≥0, s ≤ t ∧ t ≤ T ∧ t - s ≤ δ ∧
      r = euclideanDist (w t) (w s)} := by
  have hc : Continuous (fun t ↦ HilbertVec.ofVec (w t)) :=
    (HilbertVec.continuousLinearEquivVec d).symm.continuous.comp w.continuous
  obtain ⟨R, hR⟩ := ((isCompact_Icc (a := (0 : ℝ≥0)) (b := T)).image hc).isBounded.exists_norm_le
  refine ⟨R + R, ?_⟩
  rintro r ⟨s, t, hst, ht, _, rfl⟩
  rw [euclideanDist_eq_norm_sub_ofVec, ← dist_eq_norm]
  exact (dist_le_norm_add_norm _ _).trans (add_le_add
    (hR _ ⟨t, ⟨zero_le, ht⟩, rfl⟩) (hR _ ⟨s, ⟨zero_le, hst.trans ht⟩, rfl⟩))

/-- The path modulus increases with the time mesh. -/
theorem modulus_mono {d : ℕ} (w : ContinuousPath (Vec d)) (T : ℝ≥0) :
    Monotone (pathModulus w T) := by
  intro a b hab
  unfold pathModulus
  apply csSup_le_csSup (increments_bdd w T b)
  · exact ⟨0, 0, 0, le_rfl, zero_le, by simp, by simp⟩
  · rintro r ⟨s, t, hst, ht, hδ, hr⟩
    exact ⟨s, t, hst, ht, hδ.trans hab, hr⟩

private theorem compact_shift {X E : Type*} [TopologicalSpace X] [PseudoMetricSpace E]
    {C : Set X} (hC : IsCompact C) (T : ℝ≥0)
    {f : X × ℝ≥0 → E} (hf : Continuous f) {η : ℝ} (hη : 0 < η) :
    ∃ δ : ℝ≥0, 0 < δ ∧ ∀ x ∈ C, ∀ s ∈ Icc 0 T, ∀ h ≤ δ,
      dist (f (x, s + h)) (f (x, s)) ≤ η := by
  let G : ℝ≥0 × (X × ℝ≥0) → ℝ :=
    fun p => dist (f (p.2.1, p.2.2 + p.1)) (f p.2)
  have hc : Continuous G :=
    (hf.comp (continuous_snd.fst.prodMk (continuous_snd.snd.add continuous_fst))).dist
      (hf.comp continuous_snd)
  have he : ∀ᶠ h : ℝ≥0 in 𝓝 0, ∀ p ∈ C ×ˢ Icc 0 T, G (h, p) < η := by
    apply (hC.prod isCompact_Icc).eventually_forall_of_forall_eventually
    intro p _
    have hz : G (0, p) = 0 := by simp [G]
    have he' : ∀ᶠ y : ℝ in 𝓝 (G (0, p)), y < η := by
      rw [hz]
      exact eventually_lt_nhds hη
    exact (hc.tendsto (0, p)).eventually he'
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp he
  refine ⟨(r / 2).toNNReal, Real.toNNReal_pos.mpr (half_pos hr), ?_⟩
  intro x hx s hs h hh
  have hh' : (h : ℝ) ≤ r / 2 := by
    have h' := NNReal.coe_le_coe.mpr hh
    rwa [Real.coe_toNNReal _ (half_pos hr).le] at h'
  have hm : h ∈ Metric.ball 0 r := by
    rw [Metric.mem_ball, NNReal.dist_eq, NNReal.coe_zero, sub_zero, abs_of_nonneg h.coe_nonneg]
    linarith
  exact (hball hm (x, s) ⟨hx, hs⟩).le

/-- On a compact set of continuous paths, increments on a bounded time
interval vanish uniformly as the time mesh decreases. -/
theorem compact_paths_modulus {d : ℕ} {C : Set (ContinuousPath (Vec d))}
    (hC : IsCompact C) (T : ℝ≥0) {η : ℝ} (hη : 0 < η) :
    ∃ δ : ℝ≥0, 0 < δ ∧ ∀ w ∈ C, pathModulus w T δ ≤ η := by
  let f : ContinuousPath (Vec d) × ℝ≥0 → HilbertVec d :=
    fun p => HilbertVec.ofVec (p.1 p.2)
  have hc : Continuous f :=
    (HilbertVec.continuousLinearEquivVec d).symm.continuous.comp continuous_eval
  obtain ⟨δ, hδ, h⟩ := compact_shift hC T hc hη
  refine ⟨δ, hδ, fun w hw => ?_⟩
  unfold pathModulus
  apply csSup_le
  · exact ⟨0, 0, 0, le_rfl, zero_le, by simp, by simp⟩
  · rintro a ⟨s, t, hst, ht, hδ', rfl⟩
    have hh := h w hw s ⟨zero_le, hst.trans ht⟩ (t - s) hδ'
    rw [add_tsub_cancel_of_le hst] at hh
    rw [euclideanDist_eq_norm_sub_ofVec, ← dist_eq_norm]
    exact hh

private theorem compact_probability_tail {X : Type*} [TopologicalSpace X] [PolishSpace X]
    [MeasurableSpace X] [BorelSpace X] {S : Set (ProbabilityMeasure X)} (hS : IsCompact S)
    {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ C : Set X, IsCompact C ∧ ∀ μ ∈ S, μ.toMeasure Cᶜ ≤ ε := by
  let := TopologicalSpace.upgradeIsCompletelyMetrizable X
  have htight := isTightMeasureSet_of_isCompact_closure hS.closure
  obtain ⟨C, hC, htail⟩ := isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mp
    htight ε hε
  exact ⟨C, hC, fun μ hμ => htail _ ⟨μ, hμ, rfl⟩⟩

/-- Joint continuity at positive viscosity gives a compact image for the
closed strip of viscosity parameters and the compact set of initial points. -/
theorem compact_strip_modulus {d : ℕ} {V : Ioi (0 : ℝ) → Family d}
    (hV : Continuous (Function.uncurry V)) {b : ℝ} (hb : 0 < b)
    {K : Set (Vec d)} (hK : IsCompact K) (T : ℝ≥0) {η : ℝ} (hη : 0 < η)
    {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ δ : ℝ≥0, 0 < δ ∧ ∀ ν : Ioi (0 : ℝ), b ≤ ν.1 → ν.1 ≤ 1 → ∀ x ∈ K,
      (V ν x).toMeasure {w | η < pathModulus w T δ} ≤ ε := by
  let J : Set (Ioi (0 : ℝ)) := Subtype.val ⁻¹' Icc b 1
  have hJ : IsCompact J := by
    apply Topology.IsInducing.subtypeVal.isCompact_preimage' isCompact_Icc
    rw [Subtype.range_coe]
    exact fun r hr => hb.trans_le hr.1
  let S := Function.uncurry V '' (J ×ˢ K)
  have hS : IsCompact S := (hJ.prod hK).image hV
  obtain ⟨C, hC, htail⟩ := compact_probability_tail hS hε
  obtain ⟨δ, hδ, hmod⟩ := compact_paths_modulus hC T hη
  refine ⟨δ, hδ, fun ν hν hν' x hx => ?_⟩
  apply (measure_mono (show {w | η < pathModulus w T δ} ⊆ Cᶜ from
    fun w hw hmem => (not_lt_of_ge (hmod w hmem) hw))).trans
  exact htail _ ⟨(ν, x), ⟨⟨hν, hν'⟩, hx⟩, rfl⟩

end SpontaneousStochasticity.Deductions.Tightness
