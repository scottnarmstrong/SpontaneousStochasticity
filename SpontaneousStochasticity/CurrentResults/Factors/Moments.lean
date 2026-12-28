module

public import SpontaneousStochasticity.CurrentResults.Interfaces.Cells
import SpontaneousStochasticity.CurrentResults.Factors.Budget
import SpontaneousStochasticity.Cellprob.CostMoment
import SpontaneousStochasticity.Cellprob.MomentAlgebra
import Mathlib.MeasureTheory.Integral.Lebesgue.Add

/-! # Uniform moments for the supremum over all roots and both signs -/

public section

namespace SpontaneousStochasticity.CurrentResults.Factors

open Homogenization Cellprob MeasureTheory
open scoped ENNReal

variable {d : ℕ} {γ : ℝ} (hg : 0 < γ ∧ γ ≤ (1 : ℝ) / 32)

private theorem term_pow (a δ : ℝ) (i : ℕ) (x : Index d) (rev : Bool)
    (k : OmegaReg d γ) {p : ℝ} (hp : 0 ≤ p) :
    let Q := x.2.2.val
    term hg a δ i x rev k ^ p = weight (a - γ) δ p x.1 x.2.1 *
      ENNReal.ofReal ((3 : ℝ) ^ (γ * (Q.scale : ℝ)) *
        cellCostAt hg (if rev then Gauge.negateOmegaReg k else k) Q.scale (cubeCenter Q)
          (cellDyadicViscosity i)) ^ p := by
  intro Q
  have he : -a * x.2.1 - δ * x.1.val =
      (-(a - γ) * x.2.1 - δ * x.1.val) + γ * (Q.scale : ℝ) := by
    rw [scale_of_mem x.2.2.property]
    push_cast
    ring
  dsimp only [term]
  rw [he, Real.rpow_add (by norm_num), mul_assoc,
    ENNReal.ofReal_mul (by positivity), ENNReal.mul_rpow_of_nonneg _ _ hp,
    ENNReal.ofReal_rpow_of_nonneg (by positivity) hp, ← Real.rpow_mul (by norm_num)]
  rfl

private theorem sup_pow_le {ι : Type*} (f : ι → Bool → ℝ≥0∞) {p : ℝ} (hp : 0 < p) :
    (⨆ x, ⨆ rev, f x rev) ^ p ≤ ∑' x, (f x false ^ p + f x true ^ p) := by
  let S := ∑' x, (f x false ^ p + f x true ^ p)
  have h : (⨆ x, ⨆ rev, f x rev) ≤ S ^ p⁻¹ := by
    refine iSup_le fun x => iSup_le fun rev => ?_
    have hx : f x rev ^ p ≤ S := by
      refine le_trans ?_ (ENNReal.le_tsum x)
      cases rev
      · exact le_self_add
      · exact le_add_self
    simpa only [ENNReal.rpow_rpow_inv hp.ne'] using
      ENNReal.rpow_le_rpow hx (inv_nonneg.mpr hp.le)
  simpa only [ENNReal.rpow_inv_rpow hp.ne'] using ENNReal.rpow_le_rpow h hp.le

private theorem sup_moment {ι X : Type*} [Countable ι] [MeasurableSpace X] (μ : Measure X)
    (f : ι → Bool → X → ℝ≥0∞) (hf : ∀ x rev, Measurable (f x rev))
    {p : ℝ} (hp : 0 < p) (w : ι → ℝ≥0∞) (C : ℝ≥0∞)
    (h : ∀ x, (∫⁻ k, f x false k ^ p + f x true k ^ p ∂μ) ≤ w x * C) :
    (∫⁻ k, (⨆ x, ⨆ rev, f x rev k) ^ p ∂μ) ≤ (∑' x, w x) * C := by
  refine (lintegral_mono fun k => sup_pow_le (fun x rev => f x rev k) hp).trans ?_
  have hm (x : ι) : Measurable (fun k => f x false k ^ p + f x true k ^ p) :=
    ((hf x false).pow_const p).add ((hf x true).pow_const p)
  rw [lintegral_tsum (fun x => (hm x).aemeasurable), ← ENNReal.tsum_mul_right]
  exact ENNReal.tsum_le_tsum h

private theorem affine_moment {X : Type*} [MeasurableSpace X] (μ : Measure X)
    [IsProbabilityMeasure μ] {f : X → ℝ≥0∞} (hf : Measurable f)
    {p : ℝ} (hp : 2 ≤ p) {B : ℝ≥0∞} (h : (∫⁻ k, f k ^ p ∂μ) ≤ B) :
    (∫⁻ k, (2 + 2 * f k) ^ (2 : ℕ) ∂μ) ≤ 1 + 2 ^ p * (2 ^ p + 2 ^ p * B) := by
  have hp0 : 0 ≤ p := le_trans (by norm_num) hp
  have hlow := cellprob_lintegral_rpow_le_add_higher (mu := μ)
    (f := fun k => 2 + 2 * f k) (by norm_num) hp
  simp only [ENNReal.rpow_two] at hlow
  refine hlow.trans (add_le_add le_rfl ?_)
  refine (cellprob_lintegral_add_rpow_le (mu := μ) (f := fun _ => 2)
    measurable_const.aemeasurable (hf.const_mul 2).aemeasurable hp0).trans ?_
  simp_rw [ENNReal.mul_rpow_of_nonneg _ _ hp0]
  rw [lintegral_const, measure_univ, mul_one, lintegral_const_mul _ (hf.pow_const p)]
  exact mul_le_mul_right (add_le_add le_rfl (mul_le_mul_right h _)) _

private theorem moment_order (d : ℕ) {b δ : ℝ} (hb : 0 < b) (hδ : 0 < δ) :
    ∃ p : ℝ, 2 ≤ p ∧ (d : ℝ) < b * p ∧ (d : ℝ) < δ * p := by
  obtain ⟨p, hp⟩ := exists_gt (max 2 (max ((d : ℝ) / b) ((d : ℝ) / δ)))
  rw [max_lt_iff, max_lt_iff] at hp
  exact ⟨p, hp.1.le, (div_lt_iff₀' hb).1 hp.2.1, (div_lt_iff₀' hδ).1 hp.2.2⟩

/-- For Proposition 2.13 a single second moment bound works on all dyadic intervals.
The smallness threshold precedes both exponents and the law. -/
theorem budget_second_moment (d : ℕ) [NeZero d] (hd : 2 ≤ d) (c : ℝ) (hc : 0 < c) :
    ∃ g : {t : ℝ // 0 < t ∧ t ≤ 1 / 32},
      ∀ (γ : ℝ) (h : 0 < γ ∧ γ ≤ g.1) (a δ : ℝ), γ < a → 0 < δ →
        ∃ B : ℝ≥0∞, B < ⊤ ∧ ∀ (P : ProbabilityMeasure (ShellSequence d)),
          ShellLaw d γ c P → ∀ i : ℕ,
          (∫⁻ k : OmegaReg d γ, dyadicBudget ⟨h.1, h.2.trans g.2.2⟩ k a δ i ^ (2 : ℕ)
            ∂Measure.comap Subtype.val P.toMeasure) ≤ B := by
  obtain ⟨g, hg, hs, hmoment⟩ := cellCost_moments d hd c hc
  refine ⟨⟨g, hg, hs⟩, ?_⟩
  intro γ h a δ ha hδ
  let hγ : 0 < γ ∧ γ ≤ (1 : ℝ) / 32 := ⟨h.1, h.2.trans hs⟩
  obtain ⟨p, hp, hb, hdδ⟩ := moment_order d (sub_pos.mpr ha) hδ
  have hp0 : 0 < p := lt_of_lt_of_le (by norm_num) hp
  obtain ⟨C, hC, hcost⟩ := hmoment γ h.1 h.2 p (le_trans (by norm_num) hp)
  let w (x : Index d) := weight (a - γ) δ p x.1 x.2.1
  let B := (∑' x, w x) * C
  have hB : B < ⊤ := ENNReal.mul_lt_top (weight_sum hb hdδ) hC
  have ht : (2 : ℝ≥0∞) ^ p < ⊤ := ENNReal.rpow_lt_top_of_nonneg hp0.le (by norm_num)
  refine ⟨1 + 2 ^ p * (2 ^ p + 2 ^ p * B), ENNReal.add_lt_top.2
    ⟨ENNReal.one_lt_top, ENNReal.mul_lt_top ht
      (ENNReal.add_lt_top.2 ⟨ht, ENNReal.mul_lt_top ht hB⟩)⟩, ?_⟩
  intro P hP i
  let μ := Measure.comap (Subtype.val : OmegaReg d γ → ShellSequence d) P.toMeasure
  let : IsProbabilityMeasure μ := cellprob_isProbabilityMeasure_regular P hP
  have hm := measurable_term hγ P hP a δ i
  simp_rw [budget_eq]
  refine affine_moment μ (Measurable.iSup fun x => Measurable.iSup (hm x)) hp
    (sup_moment μ (term hγ a δ i) hm hp0 w C ?_)
  intro x
  let Q := x.2.2.val
  simp_rw [term_pow hγ a δ i x _ _ hp0.le, ← mul_add]
  rw [lintegral_const_mul' (weight (a - γ) δ p x.1 x.2.1) _ ENNReal.ofReal_ne_top]
  exact mul_le_mul_right (hcost P hP Q.scale (cubeCenter Q) (cellDyadicViscosity i)) _

end SpontaneousStochasticity.CurrentResults.Factors
