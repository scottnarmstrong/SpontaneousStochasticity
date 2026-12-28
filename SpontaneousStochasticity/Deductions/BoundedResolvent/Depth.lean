module

public import SpontaneousStochasticity.Deductions.InterfacesRemarks
public import SpontaneousStochasticity.CutoffRegularity.Regularity
import SpontaneousStochasticity.Cellprob.DyadicProbability
import SpontaneousStochasticity.Shell.Actions
import Mathlib.MeasureTheory.Integral.Lebesgue.Add

/-! # A common bounded-depth subsequence for each rational cube -/

public section

namespace SpontaneousStochasticity.Deductions.BoundedResolvent

open Algsuperdiff.Frozen.Assumptions Homogenization MeasureTheory Filter Set Yaglom Cellprob
open scoped ENNReal Topology

/-- Fatou's lemma for the upper tail indicators gives a finite lower limit
as soon as the uniform upper tail tends to zero. -/
theorem ae_bounded_subsequence {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (X : ℕ → Ω → ℕ) (hX : ∀ i, Measurable (X i))
    (b : ℕ → ℝ≥0∞) (hb : Tendsto b atTop (𝓝 0))
    (htail : ∀ n i, μ {j | n ≤ X i j} ≤ b n) :
    ∀ᵐ j ∂μ, ∃ N : ℕ, ∃ I : ℕ → ℕ, StrictMono I ∧ ∀ i, X (I i) j ≤ N := by
  let E (n i : ℕ) : Set Ω := {j | n ≤ X i j}
  let B (n : ℕ) : Set Ω := ⋃ k : ℕ, ⋂ i : ℕ, ⋂ _ : k ≤ i, E n i
  have hEm (n i : ℕ) : MeasurableSet (E n i) := measurableSet_le measurable_const (hX i)
  have hBm (n : ℕ) : MeasurableSet (B n) := MeasurableSet.iUnion fun k =>
    MeasurableSet.iInter fun i => MeasurableSet.iInter fun _ => hEm n i
  have hBe (n : ℕ) (j : Ω) : j ∈ B n ↔ ∀ᶠ i in atTop, n ≤ X i j := by
    simp only [B, E, mem_iUnion, mem_iInter, mem_ofPred_eq, eventually_atTop]
  have hB (n : ℕ) : μ (B n) ≤ b n := by
    let F (i : ℕ) : Ω → ℝ≥0∞ := (E n i).indicator (fun _ => 1)
    have hF (i : ℕ) : Measurable (F i) := measurable_const.indicator (hEm n i)
    have hle (j : Ω) : (B n).indicator (fun _ => (1 : ℝ≥0∞)) j ≤
        liminf (fun i => F i j) atTop := by
      by_cases hj : j ∈ B n
      · rw [indicator_of_mem hj]
        have h : ∀ᶠ i in atTop, F i j = 1 := (hBe n j).mp hj |>.mono fun i hi =>
          indicator_of_mem (show j ∈ E n i from hi) _
        rw [liminf_congr h, liminf_const]
      · rw [indicator_of_notMem hj]; exact bot_le
    calc
      μ (B n) = ∫⁻ j, (B n).indicator (fun _ => (1 : ℝ≥0∞)) j ∂μ :=
        (lintegral_indicator_one (hBm n)).symm
      _ ≤ ∫⁻ j, liminf (fun i => F i j) atTop ∂μ := lintegral_mono hle
      _ ≤ liminf (fun i => ∫⁻ j, F i j ∂μ) atTop := lintegral_liminf_le hF
      _ ≤ b n := liminf_le_of_frequently_le' (Frequently.of_forall fun i => by
        rw [show (∫⁻ j, F i j ∂μ) = μ (E n i) from lintegral_indicator_one (hEm n i)]
        exact htail n i)
  have hnull : μ (⋂ n, B n) = 0 := by
    apply le_antisymm (ge_of_tendsto' hb fun n => (measure_mono (iInter_subset B n)).trans (hB n)) bot_le
  have hae : ∀ᵐ j ∂μ, j ∉ ⋂ n, B n := by
    rw [ae_iff]; simp only [not_not]; exact hnull
  filter_upwards [hae] with j hj
  obtain ⟨N, hN⟩ : ∃ n, j ∉ B n := by simpa only [mem_iInter, not_forall] using hj
  have hfre : ∃ᶠ i in atTop, X i j ≤ N := by
    have h := not_eventually.mp (mt (hBe N j).mpr hN)
    exact h.mono fun i hi => (lt_of_not_ge hi).le
  obtain ⟨I, hI, hbound⟩ := extraction_of_frequently_atTop hfre
  exact ⟨N, I, hI, hbound⟩

/-- The dyadic viscosities decrease to zero through positive values. -/
theorem dyadic_tendsto : Tendsto cellDyadicViscosity atTop rightZero := by
  rw [rightZero, tendsto_comap_iff]
  change Tendsto (fun i : ℕ => ((2 : ℝ) ^ i)⁻¹) atTop (𝓝[>] (0 : ℝ))
  simp_rw [← inv_pow]
  exact tendsto_pow_atTop_nhdsWithin_zero_of_lt_one (by norm_num) (by norm_num)

/-- The exponential tail at the cutoff exponent tends to zero. -/
theorem depth_tail_tendsto {C γ α : ℝ} (hC : 0 < C) (hγ : 0 < γ) (hα : α < 1) :
    Tendsto (fun N : ℕ => ENNReal.ofReal (C * Real.exp
      (-((1 - α) ^ 2 * ((N : ℝ) - C)) / (C * γ)))) atTop (𝓝 0) := by
  have hp : 0 < (1 - α) ^ 2 / (C * γ) := div_pos (sq_pos_of_pos (sub_pos.mpr hα)) (mul_pos hC hγ)
  have hl : Tendsto (fun N : ℕ => ((N : ℝ) - C) * ((1 - α) ^ 2 / (C * γ))) atTop atTop :=
    (tendsto_atTop_add_const_right atTop (-C) tendsto_natCast_atTop_atTop).atTop_mul_const hp
  have he := (Real.tendsto_exp_neg_atTop_nhds_zero.comp hl).const_mul C
  have hh := ENNReal.continuous_ofReal.continuousAt.tendsto.comp he
  have heq (N : ℕ) : -( ( (N : ℝ) - C) * ((1 - α) ^ 2 / (C * γ))) =
      -((1 - α) ^ 2 * ((N : ℝ) - C)) / (C * γ) := by ring
  simpa only [Function.comp_def, heq, mul_zero, ENNReal.ofReal_zero] using hh

end SpontaneousStochasticity.Deductions.BoundedResolvent
