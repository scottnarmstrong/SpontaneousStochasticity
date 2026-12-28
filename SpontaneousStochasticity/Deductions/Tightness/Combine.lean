module

public import SpontaneousStochasticity.Deductions.Tightness.Compact

/-! # Joining small-viscosity control to the compact positive strip -/

public section

namespace SpontaneousStochasticity.Deductions.Tightness

open Filter Homogenization MarkovProcess MeasureTheory PathResults Set Viscous
open Interfaces.Tight
open SpontaneousStochasticity.Classical (pathModulus)
open scoped ENNReal NNReal Topology

/-- Decreasing the mesh preserves every bound on the measure of large increments. -/
theorem modulus_tail_mono {d : ℕ} (μ : Measure (ContinuousPath (Vec d)))
    (T : ℝ≥0) (η : ℝ) :
    Monotone (fun δ => μ {w | η < pathModulus w T δ}) := by
  intro δ δ' hδ
  apply measure_mono
  exact fun w hw => lt_of_lt_of_le hw (modulus_mono w T hδ)

abbrev SmallModulus {d : ℕ} (V : Ioi (0 : ℝ) → Family d) :=
  ∀ K : Set (Vec d), IsCompact K → ∀ T : ℝ≥0, 0 < T → ∀ η : ℝ, 0 < η →
    ∀ ε : ℝ≥0∞, 0 < ε → ∃ b : ℝ, 0 < b ∧ ∃ δ : ℝ≥0, 0 < δ ∧
      ∀ ν : Ioi (0 : ℝ), ν.1 ≤ b → ∀ x ∈ K,
        (V ν x).toMeasure {w | η < pathModulus w T δ} ≤ ε

/-- For sufficiently small mesh the compact strip and the small-viscosity
portion of the family satisfy one common probability bound. -/
theorem full_modulus {d : ℕ} {V : Ioi (0 : ℝ) → Family d}
    (hV : Continuous (Function.uncurry V)) (hsmall : SmallModulus V)
    (K : Set (Vec d)) (hK : IsCompact K) (T : ℝ≥0) (hT : 0 < T)
    (η : ℝ) (hη : 0 < η) (ε : ℝ≥0∞) (hε : 0 < ε) :
    ∃ δ : ℝ≥0, 0 < δ ∧ ∀ ν : Ioi (0 : ℝ), ν.1 ≤ 1 → ∀ x ∈ K,
      (V ν x).toMeasure {w | η < pathModulus w T δ} ≤ ε := by
  obtain ⟨b, hb, δ₁, hδ₁, h₁⟩ := hsmall K hK T hT η hη ε hε
  obtain ⟨δ₂, hδ₂, h₂⟩ := compact_strip_modulus hV hb hK T hη hε
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun ν hν x hx => ?_⟩
  rcases le_total ν.1 b with h | h
  · exact (modulus_tail_mono _ T η (min_le_left _ _)).trans (h₁ ν h x hx)
  · exact (modulus_tail_mono _ T η (min_le_right _ _)).trans (h₂ ν h hν x hx)

/-- The compact-start tightness criterion applied to the common bound for
all viscosities at most one. -/
theorem tight_of_small_modulus (hv : viscousLawsStmt) {d : ℕ} (hd : 2 ≤ d)
    {γ : ℝ} (hg : 0 < γ ∧ γ ≤ 1/32) (j : OmegaReg d γ)
    (hsmall : SmallModulus (livePathLawFor hd hg j)) :
    viscousTightFromCompacts hd hg j := by
  intro K hK
  let V := livePathLawFor hd hg j
  let S : Set (Measure (ContinuousPath (Vec d))) :=
    {μ | ∃ ν : Ioi (0 : ℝ), ν.1 ≤ 1 ∧ ∃ x ∈ K, μ = (V ν x).toMeasure}
  change IsTightMeasureSet S
  apply SpontaneousStochasticity.Classical.tightness_criterion K hK S
  · rintro μ ⟨ν, _, x, _, rfl⟩
    infer_instance
  · rintro μ ⟨ν, _, x, hx, rfl⟩
    obtain ⟨M, hM, _⟩ := (hv.2 d hd γ hg ν).2 j |>.2
    exact le_antisymm prob_le_one
      (hM.2.2.1 x ▸ measure_mono (fun w hw => by
        change w 0 = x at hw
        change w 0 ∈ K
        rw [hw]
        exact hx))
  · intro T hT η hη
    apply tendsto_order.mpr
    refine ⟨fun a ha => (not_lt_of_ge bot_le ha).elim, fun ε hε => ?_⟩
    obtain ⟨e, he, heε⟩ := exists_between hε
    obtain ⟨δ, hδ, hmod⟩ := full_modulus (hv.1 d hd γ hg j).1 hsmall K hK T hT η hη e he
    filter_upwards [(eventually_lt_nhds hδ).filter_mono
      (nhdsWithin_le_nhds (s := Ioi (0 : ℝ≥0)))] with a ha
    apply lt_of_le_of_lt _ heε
    refine iSup₂_le fun μ hμ => ?_
    obtain ⟨ν, hν, x, hx, rfl⟩ := hμ
    exact (modulus_tail_mono _ T η ha.le).trans (hmod ν hν x hx)

end SpontaneousStochasticity.Deductions.Tightness
