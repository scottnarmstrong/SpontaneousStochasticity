module

public import SpontaneousStochasticity.Cellprob.DyadicProbability
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov

/-! # Transport of almost-sure bounds through a sample-dependent gauge -/

public section

namespace SpontaneousStochasticity.Cellprob

open MeasureTheory Filter
open scoped ENNReal

/-- A finite pointwise multiplier preserves a finite liminf. -/
theorem cellprob_liminf_lt_top_of_le_mul {F G : ℕ → ℝ≥0∞} {a : ℝ≥0∞}
    (ha : a < ⊤) (hle : ∀ i, F i ≤ a * G i) (hG : liminf G atTop < ⊤) :
    liminf F atTop < ⊤ := by
  obtain ⟨B, hB, hBtop⟩ := exists_between hG
  have hf : ∃ᶠ i in atTop, G i < B :=
    frequently_lt_of_liminf_lt (isCoboundedUnder_ge_of_le (x := ⊤) _ (fun _ => le_top)) hB
  exact (liminf_le_of_frequently_le' (hf.mono fun i hi =>
    (hle i).trans (mul_le_mul_right hi.le a))).trans_lt (ENNReal.mul_lt_top ha hBtop)

/-- The finite initial indices and the eventual quadratic estimate give a
finite supremum at all indices. -/
theorem cellprob_iSup_div_quadratic_lt_top {F G : ℕ → ℝ≥0∞} {a : ℝ≥0∞}
    (ha : a < ⊤) (hle : ∀ i, F i ≤ a * G i) (hG : ∀ i, G i < ⊤)
    (htail : ∀ᶠ i in atTop, G i ≤ (1 + (i : ℝ≥0∞)) ^ (2 : ℕ)) :
    (⨆ i : ℕ, F i / (1 + (i : ℝ≥0∞)) ^ (2 : ℕ)) < ⊤ := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 htail
  let B : ℝ≥0∞ := (Finset.range N).sup G ⊔ 1
  have hB : B < ⊤ := by
    refine sup_lt_iff.2 ⟨?_, ENNReal.one_lt_top⟩
    exact Finset.sup_lt_iff (by simp) |>.2 (fun i _ => hG i)
  refine (iSup_le (fun i => ?_)).trans_lt (ENNReal.mul_lt_top ha hB)
  let t : ℝ≥0∞ := (1 + (i : ℝ≥0∞)) ^ (2 : ℕ)
  have ht1 : 1 ≤ t := one_le_pow₀ (show (1 : ℝ≥0∞) ≤ 1 + (i : ℝ≥0∞) from le_self_add)
  have ht0 : t ≠ 0 := (zero_lt_one.trans_le ht1).ne'
  have ht : t ≠ ⊤ := by dsimp only [t]; finiteness
  apply (ENNReal.div_le_iff ht0 ht).2
  refine (hle i).trans ?_
  rw [mul_assoc]
  apply mul_le_mul_right
  by_cases hi : i < N
  · have hGi : G i ≤ B := (Finset.le_sup (f := G) (Finset.mem_range.2 hi)).trans le_sup_left
    exact hGi.trans (le_mul_of_one_le_right' ht1)
  · exact (hN i (le_of_not_gt hi)).trans (le_mul_of_one_le_left' le_sup_right)

/-- A uniformly square-integrable sequence bounds finite factors, their
liminf and their quadratic growth after a finite pointwise multiplication. -/
theorem cellprob_ae_dyadic_growth {α : Type*} [MeasurableSpace α] (mu : Measure α)
    {F G : ℕ → α → ℝ≥0∞} (hG : ∀ i, Measurable (G i)) {a : α → ℝ≥0∞}
    (ha : ∀ x, a x < ⊤) (hle : ∀ i x, F i x ≤ a x * G i x)
    {C : ℝ≥0∞} (hC : C < ⊤) (hm : ∀ i, (∫⁻ x, G i x ^ (2 : ℕ) ∂mu) ≤ C) :
    ∀ᵐ x ∂mu, (∀ i, F i x < ⊤) ∧ liminf (fun i => F i x) atTop < ⊤ ∧
      (⨆ i : ℕ, F i x / (1 + (i : ℝ≥0∞)) ^ (2 : ℕ)) < ⊤ := by
  have hg (i : ℕ) : ∀ᵐ x ∂mu, G i x < ⊤ := by
    filter_upwards [ae_lt_top ((hG i).pow_const (2 : ℕ)) ((hm i).trans_lt hC).ne] with x hx
    by_contra! h
    have hgx : G i x = ⊤ := top_le_iff.1 h
    simp [hgx] at hx
  have hlim := cellprob_ae_liminf_lt_top_of_moment mu hG (p := 2) (by norm_num) hC
    (by simpa only [ENNReal.rpow_two] using hm)
  have htail := cellprob_ae_eventually_le_quadratic_of_second_moment mu hG hC hm
  filter_upwards [ae_all_iff.2 hg, hlim, htail] with x hx hxl hxt
  exact ⟨fun i => (hle i x).trans_lt (ENNReal.mul_lt_top (ha x) (hx i)),
    cellprob_liminf_lt_top_of_le_mul (ha x) (fun i => hle i x) hxl,
    cellprob_iSup_div_quadratic_lt_top (ha x) (fun i => hle i x) hx hxt⟩

end SpontaneousStochasticity.Cellprob
