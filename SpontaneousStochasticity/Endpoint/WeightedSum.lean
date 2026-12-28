module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import SpontaneousStochasticity.Endpoint.Young
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Logic.Equiv.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Constructions

/-! # The weighted dyadic convolution and the final Cauchy–Schwarz step -/

public section

namespace SpontaneousStochasticity.Endpoint

open MeasureTheory
open scoped ENNReal

/-- Distance between indices, including when the frequency lies above the smoothing scale. -/
@[expose] def endpointLag (n l : ℕ) : ℕ := ((n : ℤ) - (l : ℤ)).natAbs

/-- The nonnegative two-sided kernel in the definition of `b_n` in §10. -/
@[expose] noncomputable def endpointKernel (gamma : ℝ) (k : ℕ) : ℝ :=
  Real.sqrt (1 + (k : ℝ)) * (2 : ℝ) ^ (-gamma * (k : ℝ) / 2)

private noncomputable def weight (n : ℕ) : ℝ := (1 + (n : ℝ)) ^ (-1 / 4 : ℝ)

private theorem weight_pos (n : ℕ) : 0 < weight n := by
  unfold weight
  positivity

private theorem weight_sq (n : ℕ) :
    weight n ^ (2 : ℕ) = (Real.sqrt (1 + (n : ℝ)))⁻¹ := by
  rw [weight, ← Real.rpow_mul_natCast (by positivity), Real.sqrt_eq_rpow, ← Real.rpow_neg (by positivity)]
  norm_num

private theorem weight_le (n l : ℕ) :
    weight n ≤ (1 + (endpointLag n l : ℝ)) ^ (1 / 4 : ℝ) * weight l := by
  have hh : l ≤ n + endpointLag n l := by
    have h : (l : ℤ) - (n : ℤ) ≤ ↑(((l : ℤ) - (n : ℤ)).natAbs) := Int.le_natAbs
    rw [← neg_sub, Int.natAbs_neg] at h
    unfold endpointLag
    omega
  have hh' : 1 + (l : ℝ) ≤ (1 + (endpointLag n l : ℝ)) * (1 + (n : ℝ)) := by
    have h := (show (l : ℝ) ≤ (n : ℝ) + (endpointLag n l : ℝ) by exact_mod_cast hh)
    nlinarith only [h, mul_nonneg (Nat.cast_nonneg (α := ℝ) (endpointLag n l))
      (Nat.cast_nonneg (α := ℝ) n)]
  unfold weight
  rw [show (-1 / 4 : ℝ) = -(1 / 4) by ring, Real.rpow_neg (by positivity),
    Real.rpow_neg (by positivity), ← div_eq_mul_inv]
  apply (le_div_iff₀ (by positivity)).mpr
  rw [inv_mul_eq_div]
  apply (div_le_iff₀ (by positivity)).mpr
  rw [← Real.mul_rpow (by positivity) (by positivity)]
  exact Real.rpow_le_rpow (by positivity) hh' (by norm_num)

private noncomputable def majorant (gamma : ℝ) (z : ℤ) : ℝ :=
  (1 + (z.natAbs : ℝ)) * (2 : ℝ) ^ (-gamma * (z.natAbs : ℝ) / 2)

private theorem majorant_nonneg (gamma : ℝ) (z : ℤ) : 0 ≤ majorant gamma z := by
  unfold majorant
  positivity

private theorem kernel_mul_weight_le (gamma : ℝ) (n l : ℕ) :
    weight n * endpointKernel gamma (endpointLag n l) ≤
      majorant gamma ((n : ℤ) - l) * weight l := by
  let k := endpointLag n l
  let a := 1 + (k : ℝ)
  let r := (2 : ℝ) ^ (-gamma * (k : ℝ) / 2)
  have ha : 1 ≤ a := le_add_of_nonneg_right (Nat.cast_nonneg k)
  have hr : 0 ≤ r := by dsimp [r]; positivity
  change weight n * (Real.sqrt a * r) ≤ (a * r) * weight l
  calc
    _ ≤ (a ^ (1 / 4 : ℝ) * weight l) * (Real.sqrt a * r) :=
      mul_le_mul_of_nonneg_right (weight_le n l) (mul_nonneg (Real.sqrt_nonneg _) hr)
    _ = (a ^ (3 / 4 : ℝ) * r) * weight l := by
      rw [Real.sqrt_eq_rpow, show (3 / 4 : ℝ) = 1 / 4 + 1 / 2 by norm_num,
        Real.rpow_add (zero_lt_one.trans_le ha)]
      ring
    _ ≤ _ := by
      have h := Real.rpow_le_rpow_of_exponent_le ha (by norm_num : (3 / 4 : ℝ) ≤ 1)
      rw [Real.rpow_one] at h
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h hr) (weight_pos l).le

private theorem summable_majorant {gamma : ℝ} (hg : 0 < gamma) : Summable (majorant gamma) := by
  let r : ℝ := (2 : ℝ) ^ (-gamma / 2)
  have hr : |r| < 1 := by
    rw [abs_of_nonneg (by dsimp [r]; positivity)]
    exact Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have hn : Summable (fun k : ℕ => (1 + (k : ℝ)) * r ^ k) := by
    simp only [add_mul, one_mul]
    have hr' : ‖r‖ < 1 := by rw [Real.norm_eq_abs]; exact hr
    have H := summable_pow_mul_geometric_of_norm_lt_one 1 hr'
    exact (summable_geometric_of_abs_lt_one hr).add (by simpa only [pow_one] using H)
  have he (z : ℤ) : majorant gamma z = (1 + (z.natAbs : ℝ)) * r ^ z.natAbs := by
    unfold majorant r
    rw [← Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 2)]
    congr 2
    ring
  apply Equiv.intEquivNatSumNat.symm.summable_iff.mp
  refine Summable.sum _ ?_ ?_
  · have hnat (n : ℕ) : (Int.ofNat n).natAbs = n := rfl
    simpa only [Function.comp_def, he, Equiv.intEquivNatSumNat, Equiv.coe_fn_symm_mk,
      Sum.elim_inl, hnat] using hn
  · simpa only [Function.comp_def, he, Equiv.intEquivNatSumNat, Equiv.coe_fn_symm_mk,
      Sum.elim_inr, Int.natAbs_negSucc] using (summable_nat_add_iff 1).mpr hn

private theorem summable_ofReal_lt_top {a : ℕ → ℝ} (ha : ∀ n, 0 ≤ a n)
    (h : (∑' n, ENNReal.ofReal (a n)) < ⊤) : Summable a := by
  simpa only [ENNReal.toReal_ofReal (ha _)] using ENNReal.summable_toReal h.ne

/-- The series defining each `b_n` converges, and `b` satisfies the same
logarithmically weighted square-sum estimate as `a`. -/
theorem summable_endpoint_weighted_convolution {gamma : ℝ} (hg : 0 < gamma)
    (a : ℕ → ℝ) (ha : ∀ l, 0 ≤ a l)
    (h : Summable (fun l : ℕ => a l ^ (2 : ℕ) / Real.sqrt (1 + (l : ℝ)))) :
    let b := fun n : ℕ => ∑' l : ℕ, endpointKernel gamma (endpointLag n l) * a l
    (∀ n, Summable (fun l : ℕ => endpointKernel gamma (endpointLag n l) * a l)) ∧
    Summable (fun n : ℕ => b n ^ (2 : ℕ) / Real.sqrt (1 + (n : ℝ))) := by
  let k : ℕ → ℕ → ℝ≥0∞ := fun n l => ENNReal.ofReal (majorant gamma ((n : ℤ) - l))
  let f : ℕ → ℝ≥0∞ := fun l => ENNReal.ofReal (weight l * a l)
  let K : ℝ≥0∞ := ∑' z : ℤ, ENNReal.ofReal (majorant gamma z)
  have hK : K < ⊤ := (summable_majorant hg).tsum_ofReal_lt_top
  have hrow (n : ℕ) : ∑' l, k n l ≤ K := ENNReal.tsum_comp_le_tsum_of_injective
    (f := fun l : ℕ => (n : ℤ) - l) (by
      intro i j hij
      change (n : ℤ) - (i : ℤ) = (n : ℤ) - (j : ℤ) at hij
      omega) (fun z => ENNReal.ofReal (majorant gamma z))
  have hcol (l : ℕ) : ∑' n, k n l ≤ K := ENNReal.tsum_comp_le_tsum_of_injective
    (f := fun n : ℕ => (n : ℤ) - l) (by
      intro i j hij
      change (i : ℤ) - (l : ℤ) = (j : ℤ) - (l : ℤ) at hij
      omega) (fun z => ENNReal.ofReal (majorant gamma z))
  have hf : (∑' l, f l ^ (2 : ℕ)) < ⊤ := by
    convert h.tsum_ofReal_lt_top using 2
    funext l
    change (ENNReal.ofReal (weight l * a l)) ^ (2 : ℕ) = _
    rw [← ENNReal.ofReal_pow (mul_nonneg (weight_pos l).le (ha l)), mul_pow, weight_sq,
      div_eq_mul_inv, mul_comm]
  have hsum : (∑' n, (∑' l, k n l * f l) ^ (2 : ℕ)) < ⊤ := by
    have H := lintegral_kernel_sq_le (μ := Measure.count) (ν := Measure.count)
      k Measurable.of_discrete f Measurable.of_discrete K hK.ne
      (fun n => by rw [lintegral_count]; exact hrow n)
      (fun l => by rw [lintegral_count]; exact hcol l)
    simp only [lintegral_count] at H
    exact H.trans_lt (ENNReal.mul_lt_top (by finiteness) hf)
  let g : ℕ → ℕ → ℝ := fun n l => endpointKernel gamma (endpointLag n l) * a l
  have hg' (n l : ℕ) : 0 ≤ g n l := by
    exact mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.rpow_nonneg (by norm_num) _)) (ha l)
  have hle (n l : ℕ) : ENNReal.ofReal (weight n) * ENNReal.ofReal (g n l) ≤ k n l * f l := by
    rw [← ENNReal.ofReal_mul (weight_pos n).le, ← ENNReal.ofReal_mul (majorant_nonneg _ _)]
    apply ENNReal.ofReal_le_ofReal
    simpa only [g, mul_assoc] using
      mul_le_mul_of_nonneg_right (kernel_mul_weight_le gamma n l) (ha l)
  have hbounded (n : ℕ) :
      ENNReal.ofReal (weight n) * (∑' l, ENNReal.ofReal (g n l)) ≤ ∑' l, k n l * f l := by
    rw [← ENNReal.tsum_mul_left]
    exact ENNReal.tsum_le_tsum (hle n)
  have hgSum (n : ℕ) : Summable (g n) := by
    apply summable_ofReal_lt_top (hg' n)
    have hfin := (ENNReal.le_tsum (f := fun n => (∑' l, k n l * f l) ^ (2 : ℕ)) n).trans_lt hsum
    by_contra! htop
    have hbn := hbounded n
    rw [top_le_iff.mp htop, ENNReal.mul_top (ENNReal.ofReal_pos.mpr (weight_pos n)).ne'] at hbn
    exact hfin.ne (by rw [top_le_iff.mp hbn]; simp)
  refine ⟨hgSum, summable_ofReal_lt_top (fun _ => by positivity) ?_⟩
  apply lt_of_le_of_lt (ENNReal.tsum_le_tsum fun n => ?_) hsum
  have hbn := hbounded n
  rw [← ENNReal.ofReal_tsum_of_nonneg (hg' n) (hgSum n)] at hbn
  have hs : ENNReal.ofReal ((∑' l, g n l) ^ (2 : ℕ) / Real.sqrt (1 + (n : ℝ))) =
      (ENNReal.ofReal (weight n) * ENNReal.ofReal (∑' l, g n l)) ^ (2 : ℕ) := by
    rw [← ENNReal.ofReal_mul (weight_pos n).le, ← ENNReal.ofReal_pow
      (mul_nonneg (weight_pos n).le (tsum_nonneg (hg' n))), mul_pow, weight_sq,
      div_eq_mul_inv, mul_comm]
  exact hs.trans_le (pow_le_pow_left' hbn 2)

/-- The last Cauchy–Schwarz step of §10, written using the sum-of-squares bound. -/
theorem summable_endpoint_weighted_product (b c : ℕ → ℝ)
    (hb : ∀ n, 0 ≤ b n) (hc : ∀ n, 0 ≤ c n)
    (hbs : Summable (fun n => b n ^ (2 : ℕ) / Real.sqrt (1 + (n : ℝ))))
    (hcs : Summable (fun n => c n ^ (2 : ℕ) / Real.sqrt (1 + (n : ℝ)))) :
    Summable (fun n => b n * c n / Real.sqrt (1 + (n : ℝ))) := by
  apply Summable.of_nonneg_of_le (fun n => div_nonneg (mul_nonneg (hb n) (hc n)) (Real.sqrt_nonneg _))
    (fun n => ?_) (hbs.add hcs)
  rw [← add_div]
  apply div_le_div_of_nonneg_right _ (Real.sqrt_nonneg _)
  nlinarith only [sq_nonneg (b n - c n), mul_nonneg (hb n) (hc n)]

end SpontaneousStochasticity.Endpoint
