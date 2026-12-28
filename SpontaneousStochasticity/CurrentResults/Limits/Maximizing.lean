module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Topology.Order.IsLUB
import Mathlib.Analysis.Real.Sqrt

/-! # Maximizing a quadratic functional with a possibly singular positive operator -/

public section

namespace SpontaneousStochasticity.CurrentResults.Limits

open Filter
open scoped ENNReal Topology

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {D : H →L[ℝ] H} {q : H} {s : ℝ}

/-- Maximization on a line makes the linear and quadratic terms equal.
Boundedness forces the linear term to vanish on the null directions. -/
private theorem optimize_ray (hD : ∀ x, 0 ≤ inner ℝ x (D x))
    (hs : ∀ x, 2 * inner ℝ q x - inner ℝ x (D x) ≤ s) (x : H) :
    ∃ h, inner ℝ q h = inner ℝ h (D h) ∧
      2 * inner ℝ q x - inner ℝ x (D x) ≤ inner ℝ h (D h) := by
  by_cases hb : inner ℝ x (D x) = 0
  · have ha : inner ℝ q x = 0 := by
      by_contra hn
      have hh := hs (((s + 1) / inner ℝ q x) • x)
      rw [map_smul, real_inner_smul_left, real_inner_smul_right,
        real_inner_smul_right, hb, mul_zero, mul_zero, sub_zero, div_mul_cancel₀ _ hn] at hh
      have hz := hs 0
      simp only [inner_zero_right, inner_zero_left, mul_zero, sub_zero] at hz
      linarith
    exact ⟨0, by simp, by simp [ha, hb]⟩
  have hb' := lt_of_le_of_ne (hD x) (Ne.symm hb)
  let t := inner ℝ q x / inner ℝ x (D x)
  have he : t * inner ℝ x (D x) = inner ℝ q x := div_mul_cancel₀ _ hb
  refine ⟨t • x, ?_, ?_⟩
  · rw [map_smul, real_inner_smul_left, real_inner_smul_right, real_inner_smul_right, he]
  · rw [map_smul, real_inner_smul_left, real_inner_smul_right, ← he]
    nlinarith only [mul_nonneg (sq_nonneg (t - 1)) hb'.le]

/-- The supremum over normalized directions is the same real number as the
original supremum whenever the latter is finite. -/
private theorem normalized_sequence (hD : ∀ x, 0 ≤ inner ℝ x (D x))
    {S : ℝ≥0∞} (hS : S = ⨆ x, ENNReal.ofReal (2 * inner ℝ q x - inner ℝ x (D x)))
    (hfin : S < ⊤) :
    ∃ h : ℕ → H, (∀ n, inner ℝ q (h n) = inner ℝ (h n) (D (h n))) ∧
      Tendsto (fun n => inner ℝ (h n) (D (h n))) atTop (𝓝 S.toReal) := by
  have hs (x : H) : 2 * inner ℝ q x - inner ℝ x (D x) ≤ S.toReal := by
    apply (ENNReal.ofReal_le_iff_le_toReal hfin.ne).mp
    rw [hS]
    exact le_iSup (fun y => ENNReal.ofReal (2 * inner ℝ q y - inner ℝ y (D y))) x
  let A := {a : ℝ | ∃ h, inner ℝ q h = inner ℝ h (D h) ∧ inner ℝ h (D h) = a}
  have hz : (0 : ℝ) ∈ A := ⟨0, by simp, by simp⟩
  have hsup : IsLUB A S.toReal := by
    constructor
    · rintro _ ⟨h, he, rfl⟩
      linarith only [hs h, he]
    · intro a ha
      apply (ENNReal.le_ofReal_iff_toReal_le hfin.ne (ha hz)).mp
      rw [hS]
      refine iSup_le fun x => ENNReal.ofReal_le_ofReal ?_
      obtain ⟨h, hh, hle⟩ := optimize_ray hD hs x
      exact hle.trans (ha ⟨h, hh, rfl⟩)
  obtain ⟨u, _, _, hu, hmem⟩ := hsup.exists_seq_monotone_tendsto ⟨0, hz⟩
  choose h he hv using (show ∀ n, ∃ h, inner ℝ q h = inner ℝ h (D h) ∧
    inner ℝ h (D h) = u n from hmem)
  exact ⟨h, he, hu.congr fun n => (hv n).symm⟩

/-- A step in the direction of the error gains at least the squared error
times the reciprocal of the operator bound. -/
private theorem improvement {a : ℝ} (ha : 0 < a)
    (hsym : ∀ x y, inner ℝ x (D y) = inner ℝ (D x) y)
    (hD : ∀ x, inner ℝ x (D x) ≤ a⁻¹ * ‖x‖ ^ 2)
    (hs : ∀ x, 2 * inner ℝ q x - inner ℝ x (D x) ≤ s) (h : H) :
    2 * inner ℝ q h - inner ℝ h (D h) + a * ‖q - D h‖ ^ 2 ≤ s := by
  let g := q - D h
  have he : inner ℝ q g - inner ℝ (D h) g = ‖g‖ ^ 2 := by
    rw [← inner_sub_left]
    exact real_inner_self_eq_norm_sq g
  have hb : a * inner ℝ g (D g) ≤ ‖g‖ ^ 2 := by
    simpa only [← mul_assoc, mul_inv_cancel₀ ha.ne', one_mul] using
      mul_le_mul_of_nonneg_left (hD g) ha.le
  have ht := hs (h + a • g)
  simp only [map_add, map_smul, inner_add_left, inner_add_right, real_inner_smul_left,
    real_inner_smul_right, hsym h g, real_inner_comm g (D h)] at ht
  rw [real_inner_comm g (D h)] at he
  change _ + a * ‖g‖ ^ 2 ≤ s
  linarith only [ht, congrArg (a * ·) he, mul_le_mul_of_nonneg_left hb ha.le]

/-- Proposition 10.5, Step 2. A finite supremum gives directions whose images
approach the target and whose quadratic values approach the supremum. -/
theorem maximizing_sequence {a : ℝ} (ha : 0 < a)
    (hsym : ∀ x y, inner ℝ x (D y) = inner ℝ (D x) y)
    (hD : ∀ x, 0 ≤ inner ℝ x (D x) ∧ inner ℝ x (D x) ≤ a⁻¹ * ‖x‖ ^ 2)
    {S : ℝ≥0∞} (hS : S = ⨆ x, ENNReal.ofReal (2 * inner ℝ q x - inner ℝ x (D x)))
    (hfin : S < ⊤) :
    ∃ h : ℕ → H, Tendsto (fun n => D (h n)) atTop (𝓝 q) ∧
      Tendsto (fun n => inner ℝ (h n) (D (h n))) atTop (𝓝 S.toReal) := by
  obtain ⟨h, he, hv⟩ := normalized_sequence (fun x => (hD x).1) hS hfin
  refine ⟨h, tendsto_iff_norm_sub_tendsto_zero.mpr ?_, hv⟩
  have hs (x : H) : 2 * inner ℝ q x - inner ℝ x (D x) ≤ S.toReal := by
    apply (ENNReal.ofReal_le_iff_le_toReal hfin.ne).mp
    rw [hS]
    exact le_iSup (fun y => ENNReal.ofReal (2 * inner ℝ q y - inner ℝ y (D y))) x
  have ht : Tendsto (fun n => (S.toReal - inner ℝ (h n) (D (h n))) / a) atTop (𝓝 0) := by
    simpa only [sub_self, zero_div] using ((tendsto_const_nhds (x := S.toReal)).sub hv).div_const a
  have ht' : Tendsto (fun n => ‖D (h n) - q‖ ^ 2) atTop (𝓝 0) := by
    refine squeeze_zero (fun n => sq_nonneg _) (fun n => ?_) ht
    rw [le_div_iff₀ ha, norm_sub_rev]
    linarith only [improvement ha hsym (fun x => (hD x).2) hs (h n), he n]
  simpa only [Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using ht'.sqrt

end SpontaneousStochasticity.CurrentResults.Limits
