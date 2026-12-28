module

public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import Mathlib.Analysis.PSeries
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli

/-! # Fatou and Borel–Cantelli for dyadic viscosity factors -/

public section

namespace SpontaneousStochasticity.Cellprob

open MeasureTheory Filter
open scoped ENNReal

/-- Uniform positive moments imply a pointwise finite liminf almost everywhere. -/
theorem cellprob_ae_liminf_lt_top_of_moment {X : Type*} [MeasurableSpace X]
    (mu : Measure X) {F : ℕ → X → ℝ≥0∞} (hF : ∀ i, Measurable (F i))
    {p : ℝ} (hp : 0 < p) {C : ℝ≥0∞} (hC : C < ⊤)
    (hbound : ∀ i, (∫⁻ x, F i x ^ p ∂mu) ≤ C) :
    ∀ᵐ x ∂mu, liminf (fun i => F i x) atTop < ⊤ := by
  let G (i : ℕ) (x : X) := F i x ^ p
  have hG (i : ℕ) : Measurable (G i) := (hF i).pow_const p
  have hGinf : (∫⁻ x, liminf (fun i => G i x) atTop ∂mu) ≤ C :=
    (lintegral_liminf_le hG).trans
      (liminf_le_of_frequently_le' (Frequently.of_forall hbound))
  filter_upwards [ae_lt_top (Measurable.liminf hG) (hGinf.trans_lt hC).ne] with x hx
  obtain ⟨B, hlt, hB⟩ := exists_between hx
  have hfreq : ∃ᶠ i in atTop, G i x < B :=
    frequently_lt_of_liminf_lt (isCoboundedUnder_ge_of_le (x := ⊤) _ (fun _ => le_top)) hlt
  have hle : liminf (fun i => F i x) atTop ≤ B ^ p⁻¹ := by
    refine liminf_le_of_frequently_le' (hfreq.mono fun i hi => ?_)
    have h := ENNReal.rpow_le_rpow hi.le (inv_nonneg.mpr hp.le)
    simpa only [G, ENNReal.rpow_rpow_inv hp.ne'] using h
  exact hle.trans_lt (lt_top_iff_ne_top.mpr (ENNReal.rpow_ne_top_of_nonneg
    (inv_nonneg.mpr hp.le) hB.ne))

/-- Uniform second moments imply eventual growth at most `(1+i)^2`.
The proof uses the summable fourth-power tail from Markov's inequality. -/
theorem cellprob_ae_eventually_le_quadratic_of_second_moment
    {X : Type*} [MeasurableSpace X] (mu : Measure X)
    {F : ℕ → X → ℝ≥0∞} (hF : ∀ i, Measurable (F i))
    {C : ℝ≥0∞} (hC : C < ⊤) (hbound : ∀ i, (∫⁻ x, F i x ^ (2 : ℕ) ∂mu) ≤ C) :
    ∀ᵐ x ∂mu, ∀ᶠ i in atTop, F i x ≤ (1 + (i : ℝ≥0∞)) ^ (2 : ℕ) := by
  let a (i : ℕ) : ℝ≥0∞ := (1 + (i : ℝ≥0∞)) ^ (2 : ℕ)
  let bad (i : ℕ) : Set X := {x | a i < F i x}
  have hpos (i : ℕ) : a i ^ (2 : ℕ) ≠ 0 := by dsimp [a]; positivity
  have hfin (i : ℕ) : a i ^ (2 : ℕ) ≠ ⊤ := by dsimp [a]; finiteness
  have hmarkov (i : ℕ) : mu (bad i) ≤ C * (a i ^ (2 : ℕ))⁻¹ := by
    calc
      mu (bad i) ≤ mu {x | a i ^ (2 : ℕ) ≤ F i x ^ (2 : ℕ)} :=
        measure_mono fun x hx => by
          change a i < F i x at hx
          exact pow_le_pow_left' hx.le _
      _ ≤ C / a i ^ (2 : ℕ) :=
        (ENNReal.le_div_iff_mul_le (Or.inl (hpos i)) (Or.inl (hfin i))).2
          (by
            rw [mul_comm]
            exact (mul_meas_ge_le_lintegral ((hF i).pow_const (2 : ℕ)) _).trans (hbound i))
      _ = _ := div_eq_mul_inv _ _
  have hs : Summable (fun i : ℕ => 1 / (1 + (i : ℝ)) ^ (4 : ℕ)) := by
    have h := (Real.summable_one_div_nat_pow (p := 4)).2 (by norm_num)
    simpa only [Nat.cast_add, Nat.cast_one, add_comm _ (1 : ℝ)] using
      (summable_nat_add_iff 1).2 h
  have he (i : ℕ) : (a i ^ (2 : ℕ))⁻¹ = ENNReal.ofReal (1 / (1 + (i : ℝ)) ^ (4 : ℕ)) := by
    rw [show a i ^ (2 : ℕ) = ENNReal.ofReal ((1 + (i : ℝ)) ^ (4 : ℕ)) by
      rw [ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_add zero_le_one (by positivity),
        ENNReal.ofReal_one, ENNReal.ofReal_natCast]
      exact (pow_mul _ 2 2).symm]
    rw [one_div, ENNReal.ofReal_inv_of_pos (by positivity)]
  have hsum : (∑' i, mu (bad i)) ≠ ⊤ := by
    refine (lt_of_le_of_lt (ENNReal.tsum_le_tsum hmarkov) ?_).ne
    simp_rw [he]
    rw [ENNReal.tsum_mul_left]
    exact ENNReal.mul_lt_top hC (lt_top_iff_ne_top.mpr hs.tsum_ofReal_ne_top)
  filter_upwards [ae_eventually_notMem hsum] with x hx
  exact hx.mono fun i hi => le_of_not_gt hi

end SpontaneousStochasticity.Cellprob
