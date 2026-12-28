module

public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
public import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.Moments.Variance
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Second and fourth moments of independent sums

We use a common bound for the individual norms. Factoring the mixed terms
requires independence but allows a different law at each index.
-/

public section

namespace SpontaneousStochasticity.BlockExpansion.LocalSums

open MeasureTheory ProbabilityTheory
open scoped ENNReal

variable {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

private lemma even_moment {f : Ω → ℝ} {n : ℕ} (hn : n ≠ 0) (he : Even n)
    (hf : MemLp f n μ) :
    lpNorm f n μ ^ n = ∫ ω, f ω ^ n ∂μ := by
  rw [lpNorm_eq_integral_norm_rpow_toReal (by exact_mod_cast hn) (by simp)
    hf.aestronglyMeasurable, ENNReal.toReal_natCast]
  rw [Real.rpow_inv_natCast_pow (integral_nonneg fun _ => by positivity) hn]
  simp only [Real.rpow_natCast, Real.norm_eq_abs, he.pow_abs]

private lemma second_moment {f : Ω → ℝ} (hf : MemLp f 2 μ) :
    lpNorm f 2 μ ^ 2 = ∫ ω, f ω ^ 2 ∂μ := by
  simpa using even_moment (n := 2) (by decide) (by decide) (μ := μ) (f := f) (by simpa)

private lemma fourth_moment {f : Ω → ℝ} (hf : MemLp f 4 μ) :
    lpNorm f 4 μ ^ 4 = ∫ ω, f ω ^ 4 ∂μ := by
  simpa using even_moment (n := 4) (by decide) (by decide) (μ := μ) (f := f) (by simpa)

private lemma sum_mean_zero {Z : ι → Ω → ℝ} (hZ : ∀ i, Integrable (Z i) μ)
    (h0 : ∀ i, ∫ ω, Z i ω ∂μ = 0) (s : Finset ι) :
    ∫ ω, (∑ i ∈ s, Z i) ω ∂μ = 0 := by
  simp only [Finset.sum_apply, integral_finsetSum s (fun i _ => hZ i), h0,
    Finset.sum_const_zero]

variable [IsProbabilityMeasure μ]

private lemma second_sum_le {Z : ι → Ω → ℝ} (hind : iIndepFun Z μ)
    (hZ : ∀ i, MemLp (Z i) 2 μ) (h0 : ∀ i, ∫ ω, Z i ω ∂μ = 0)
    {B : ℝ} (hb : ∀ i, lpNorm (Z i) 2 μ ≤ B) (s : Finset ι) :
    (∫ ω, ((∑ i ∈ s, Z i) ω) ^ 2 ∂μ) ≤ s.card * B ^ 2 := by
  have hs := memLp_finsetSum' s fun i _ => hZ i
  have hs0 := sum_mean_zero (fun i => (hZ i).integrable (by norm_num)) h0 s
  rw [← variance_of_integral_eq_zero hs.aemeasurable hs0,
    IndepFun.variance_sum (fun i _ => hZ i) (fun _ _ _ _ hij => hind.indepFun hij)]
  calc
    _ ≤ ∑ _i ∈ s, B ^ 2 := by
      refine Finset.sum_le_sum fun i _ => ?_
      rw [variance_of_integral_eq_zero (hZ i).aemeasurable (h0 i), ← second_moment (hZ i)]
      exact pow_le_pow_left₀ lpNorm_nonneg (hb i) _
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]

-- The two-variable expansion is the induction step even for unequal laws.
private theorem integrable_pow_of_memLp_four {f : Ω → ℝ} (hf : MemLp f 4 μ)
    {k : ℕ} (hk : k ≤ 4) : Integrable (fun ω ↦ f ω ^ k) μ := by
  have hp : (k : ℝ≥0∞) ≤ 4 := by exact_mod_cast hk
  apply ((hf.mono_exponent hp).integrable_norm_pow').mono'
  · exact hf.aestronglyMeasurable.pow _
  · exact Filter.Eventually.of_forall fun ω ↦ by rw [norm_pow]

private theorem integral_fourth_add {f g : Ω → ℝ} (hf : MemLp f 4 μ)
    (hg : MemLp g 4 μ) (hind : IndepFun f g μ) (hf0 : ∫ ω, f ω ∂μ = 0)
    (hg0 : ∫ ω, g ω ∂μ = 0) :
    (∫ ω, (f ω + g ω) ^ 4 ∂μ) =
      (∫ ω, f ω ^ 4 ∂μ) + (∫ ω, g ω ^ 4 ∂μ) +
        6 * (∫ ω, f ω ^ 2 ∂μ) * (∫ ω, g ω ^ 2 ∂μ) := by
  have mixed (a b : ℕ) (ha : a ≤ 4) (hb : b ≤ 4) :
      Integrable (fun ω ↦ f ω ^ a * g ω ^ b) μ ∧
        (∫ ω, f ω ^ a * g ω ^ b ∂μ) =
          (∫ ω, f ω ^ a ∂μ) * (∫ ω, g ω ^ b ∂μ) := by
    have h := hind.comp (φ := fun x ↦ x ^ a) (ψ := fun x ↦ x ^ b)
      (measurable_id.pow_const _) (measurable_id.pow_const _)
    have hfa := integrable_pow_of_memLp_four hf ha
    have hgb := integrable_pow_of_memLp_four hg hb
    exact ⟨h.integrable_mul hfa hgb,
      h.integral_fun_mul_eq_mul_integral hfa.aestronglyMeasurable hgb.aestronglyMeasurable⟩
  obtain ⟨h31, e31⟩ := mixed 3 1 (by decide) (by decide)
  obtain ⟨h22, e22⟩ := mixed 2 2 (by decide) (by decide)
  obtain ⟨h13, e13⟩ := mixed 1 3 (by decide) (by decide)
  have h4f := integrable_pow_of_memLp_four hf (k := 4) le_rfl
  have h4g := integrable_pow_of_memLp_four hg (k := 4) le_rfl
  calc
    _ = ∫ ω, (((f ω ^ 4 + g ω ^ 4) + 4 * (f ω ^ 3 * g ω ^ 1)) +
        6 * (f ω ^ 2 * g ω ^ 2)) + 4 * (f ω ^ 1 * g ω ^ 3) ∂μ := by
          congr with ω
          ring
    _ = _ := by
      have h44 : Integrable (fun ω ↦ f ω ^ 4 + g ω ^ 4) μ := h4f.add h4g
      have hA : Integrable (fun ω ↦ f ω ^ 4 + g ω ^ 4 + 4 * (f ω ^ 3 * g ω ^ 1)) μ :=
        h44.add (h31.const_mul 4)
      have hB : Integrable (fun ω ↦ f ω ^ 4 + g ω ^ 4 + 4 * (f ω ^ 3 * g ω ^ 1) +
          6 * (f ω ^ 2 * g ω ^ 2)) μ := hA.add (h22.const_mul 6)
      rw [integral_add hB (h13.const_mul 4), integral_add hA (h22.const_mul 6),
        integral_add h44 (h31.const_mul 4), integral_add h4f h4g]
      simp only [pow_one] at e31 e13
      simp only [integral_const_mul, e31, e22, e13, pow_one, hf0, hg0, mul_zero, zero_mul,
        add_zero]
      ring

private lemma norm_mono {f : Ω → ℝ} {p q : ℝ≥0∞} (hf : MemLp f q μ) (hpq : p ≤ q) :
    lpNorm f p μ ≤ lpNorm f q μ :=
  ENNReal.toReal_mono hf.eLpNorm_ne_top (eLpNorm_le_eLpNorm_of_exponent_le hpq)

private lemma fourth_sum_le {Z : ι → Ω → ℝ} (hind : iIndepFun Z μ)
    (hZ : ∀ i, MemLp (Z i) 4 μ) (h0 : ∀ i, ∫ ω, Z i ω ∂μ = 0)
    {B : ℝ} (hb : ∀ i, lpNorm (Z i) 4 μ ≤ B) (s : Finset ι) :
    (∫ ω, ((∑ i ∈ s, Z i) ω) ^ 4 ∂μ) ≤ 3 * (s.card : ℝ) ^ 2 * B ^ 4 := by
  classical
  have h2 i := (hZ i).mono_exponent (by norm_num : (2 : ℝ≥0∞) ≤ 4)
  have hb2 i : lpNorm (Z i) 2 μ ≤ B := (norm_mono (hZ i) (by norm_num)).trans (hb i)
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i t hi ih =>
    have ht := memLp_finsetSum' t fun j _ => hZ j
    have ht0 := sum_mean_zero (fun j => (hZ j).integrable (by norm_num)) h0 t
    have hInd := (hind.indepFun_finsetSum_of_notMem₀ (fun j => (hZ j).aemeasurable) hi).symm
    rw [Finset.sum_insert hi, Finset.card_insert_of_notMem hi, Nat.cast_add, Nat.cast_one]
    simp only [Pi.add_apply, integral_fourth_add (hZ i) ht hInd (h0 i) ht0,
      ← fourth_moment (hZ i), ← second_moment (h2 i)]
    calc
      _ ≤ B ^ 4 + 3 * (t.card : ℝ) ^ 2 * B ^ 4 +
          6 * B ^ 2 * ((t.card : ℝ) * B ^ 2) := by
        refine add_le_add (add_le_add (pow_le_pow_left₀ lpNorm_nonneg (hb i) _) ih) ?_
        exact mul_le_mul (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ lpNorm_nonneg (hb2 i) _) (by norm_num))
          (second_sum_le hind h2 h0 hb2 t) (integral_nonneg fun _ => sq_nonneg _) (by positivity)
      _ ≤ _ := by linarith only [show 0 ≤ B ^ 4 by positivity]

private lemma center_le {p : ℝ≥0∞} (hp : 1 ≤ p) {f : Ω → ℝ} (hf : MemLp f p μ) :
    lpNorm (fun ω => f ω - ∫ ξ, f ξ ∂μ) p μ ≤ 2 * lpNorm f p μ := by
  have hi : ‖∫ ω, f ω ∂μ‖ ≤ lpNorm f p μ := by
    refine (norm_integral_le_integral_norm f).trans ?_
    rw [← lpNorm_one_eq_integral_norm hf.aestronglyMeasurable]
    exact norm_mono hf hp
  calc
    _ ≤ lpNorm f p μ + lpNorm (fun _ : Ω => ∫ ω, f ω ∂μ) p μ := lpNorm_sub_le hf hp
    _ ≤ _ := by
      rw [lpNorm_const (ne_of_gt (zero_lt_one.trans_le hp)) (by infer_instance : NeZero μ).out,
        probReal_univ, Real.one_rpow, mul_one, two_mul]
      exact add_le_add le_rfl hi

/-- For either exponent in Lemma 5.2, centering and summing an independent
family costs at most three times the square root of the number of terms. -/
theorem independent_sum_le {p : ℝ≥0∞} (hp : p = 2 ∨ p = 4) {Y : ι → Ω → ℝ}
    (hind : iIndepFun Y μ) (hY : ∀ i, MemLp (Y i) p μ)
    {B : ℝ} (hB : 0 ≤ B) (hb : ∀ i, lpNorm (Y i) p μ ≤ B) (s : Finset ι) :
    lpNorm (∑ i ∈ s, fun ω => Y i ω - ∫ ξ, Y i ξ ∂μ) p μ ≤
      3 * Real.sqrt s.card * B := by
  have hp1 : 1 ≤ p := by rcases hp with rfl | rfl <;> norm_num
  let Z (i : ι) (ω : Ω) := Y i ω - ∫ ξ, Y i ξ ∂μ
  have hZ (i : ι) : MemLp (Z i) p μ := (hY i).sub (memLp_const _)
  have hI : iIndepFun Z μ :=
    hind.comp (fun i x => x - ∫ ξ, Y i ξ ∂μ) fun _ => measurable_id.sub_const _
  have h0 (i : ι) : ∫ ω, Z i ω ∂μ = 0 := by
    dsimp only [Z]
    rw [integral_sub ((hY i).integrable hp1) (integrable_const _),
      integral_const, probReal_univ, one_smul, sub_self]
  have hbound (i : ι) : lpNorm (Z i) p μ ≤ 2 * B :=
    (center_le hp1 (hY i)).trans (mul_le_mul_of_nonneg_left (hb i) (by norm_num))
  have hs := memLp_finsetSum' s fun i _ => hZ i
  change lpNorm (∑ i ∈ s, Z i) p μ ≤ _
  rcases hp with rfl | rfl
  · apply le_of_pow_le_pow_left₀ (by decide : (2 : ℕ) ≠ 0) (by positivity)
    rw [second_moment hs, mul_pow, mul_pow, Real.sq_sqrt (by positivity)]
    refine (second_sum_le hI hZ h0 hbound s).trans ?_
    linarith only [show 0 ≤ (s.card : ℝ) * B ^ 2 by positivity]
  · apply le_of_pow_le_pow_left₀ (by decide : (4 : ℕ) ≠ 0) (by positivity)
    have hsq : Real.sqrt s.card ^ 4 = (s.card : ℝ) ^ 2 := by
      rw [show 4 = 2 * 2 from rfl, pow_mul, Real.sq_sqrt (by positivity)]
    rw [fourth_moment hs, mul_pow, mul_pow, hsq]
    refine (fourth_sum_le hI hZ h0 hbound s).trans ?_
    linarith only [show 0 ≤ (s.card : ℝ) ^ 2 * B ^ 4 by positivity]

end SpontaneousStochasticity.BlockExpansion.LocalSums
