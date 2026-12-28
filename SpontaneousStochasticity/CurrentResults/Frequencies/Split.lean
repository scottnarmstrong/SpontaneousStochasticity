module

public import SpontaneousStochasticity.Statements.Defs.HasSobolevNormLE
public import SpontaneousStochasticity.Statements.Defs.Yaglom.WholeL2
import SpontaneousStochasticity.CurrentResults.Frequencies.Restricted
import SpontaneousStochasticity.CurrentResults.Frequencies.Weights

/-! # The frequency split at a viscosity-dependent radius -/

public section

namespace SpontaneousStochasticity.CurrentResults.Frequencies

open Homogenization MeasureTheory FourierTransform Yaglom

variable {d : ℕ} {s t ν κ : ℝ}

local notation "E" => EuclideanSpace ℝ (Fin d)

private theorem low_weight (hs : 0 < s) (hs' : s ≤ 1) (hν : 0 < ν)
    {N x : ℝ} (hN : 1 ≤ N) (hx : 0 ≤ x) (hxN : x ≤ N)
    (he : N ^ (2 * s) = (ν ^ κ)⁻¹) :
    ν ^ κ * (1 + x ^ 2) ^ s ≤ 2 := by
  have hn : 0 ≤ N := zero_le_one.trans hN
  have h : 1 + x ^ 2 ≤ 2 * N ^ 2 := by
    rw [two_mul]
    exact add_le_add (one_le_pow₀ hN) (pow_le_pow_left₀ hx hxN _)
  have htwo : (2 : ℝ) ^ s ≤ 2 := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le
      (by norm_num : (1 : ℝ) ≤ 2) hs'
  have hn' : (N ^ 2) ^ s = (ν ^ κ)⁻¹ := by
    rw [← Real.rpow_natCast_mul hn, Nat.cast_ofNat, he]
  calc
    _ ≤ ν ^ κ * (2 * N ^ 2) ^ s := by gcongr
    _ = ν ^ κ * ((2 : ℝ) ^ s * (ν ^ κ)⁻¹) := by
      rw [Real.mul_rpow (by norm_num) (sq_nonneg _), hn']
    _ = (2 : ℝ) ^ s := by
      rw [mul_left_comm, mul_inv_cancel₀ (by positivity), mul_one]
    _ ≤ _ := htwo

private theorem high_weight (hst : s < t) {N x : ℝ} (hN : 1 ≤ N) (hxN : N < x) :
    (1 + x ^ 2) ^ s ≤ (N ^ (s - t)) ^ 2 * (1 + x ^ 2) ^ t := by
  have hn : 0 < N := zero_lt_one.trans_le hN
  have h : N ^ 2 ≤ 1 + x ^ 2 :=
    (pow_le_pow_left₀ hn.le hxN.le 2).trans (le_add_of_nonneg_left zero_le_one)
  have hb := Real.rpow_le_rpow_of_nonpos (by positivity : 0 < N ^ 2) h (sub_nonpos.mpr hst.le)
  rw [← Real.rpow_natCast_mul hn.le, mul_comm, Real.rpow_mul_natCast hn.le] at hb
  calc
    _ = (1 + x ^ 2) ^ (s - t) * (1 + x ^ 2) ^ t := by
      rw [← Real.rpow_add (by positivity), sub_add_cancel]
    _ ≤ _ := mul_le_mul_of_nonneg_right hb (by positivity)

private theorem cutoff (hs : 0 < s) (hs' : s ≤ 1) (hst : s < t)
    (hν : 0 < ν) (hν' : ν ≤ 1) (hκ : 0 < κ) :
    ∃ m : E → ℝ, Measurable m ∧ (∀ x, m (-x) = m x) ∧ (∀ x, 0 ≤ m x) ∧
      (∀ x, ν ^ κ * m x ≤ 2) ∧ (∀ x, m x ≤ (1 + ‖x‖ ^ 2) ^ t) ∧
      ∀ x, (1 + ‖x‖ ^ 2) ^ s ≤
        m x + (ν ^ (κ * (t - s) / (2 * s))) ^ 2 * (1 + ‖x‖ ^ 2) ^ t := by
  let N := ν ^ (-κ / (2 * s))
  have hN : 1 ≤ N :=
    Real.one_le_rpow_of_pos_of_le_one_of_nonpos hν hν'
      (div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity))
  have he : N ^ (2 * s) = (ν ^ κ)⁻¹ := by
    unfold N
    rw [← Real.rpow_mul hν.le, div_mul_cancel₀ _ (by positivity), Real.rpow_neg hν.le]
  have he' : N ^ (s - t) = ν ^ (κ * (t - s) / (2 * s)) := by
    unfold N
    rw [← Real.rpow_mul hν.le]
    congr 1
    ring
  let m := fun x : E => if ‖x‖ ≤ N then (1 + ‖x‖ ^ 2) ^ s else 0
  refine ⟨m, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact Measurable.ite (measurableSet_le measurable_norm measurable_const)
      (by fun_prop) measurable_const
  · intro x
    simp only [m, norm_neg]
  · intro x
    unfold m
    split <;> positivity
  · intro x
    unfold m
    split
    · exact low_weight hs hs' hν hN (norm_nonneg _) ‹_› he
    · norm_num
  · intro x
    unfold m
    split
    · exact Real.rpow_le_rpow_of_exponent_le (le_add_of_nonneg_right (sq_nonneg _)) hst.le
    · positivity
  · intro x
    unfold m
    split
    · exact le_add_of_nonneg_right (by positivity)
    · rw [zero_add, ← he']
      exact high_weight hst hN (lt_of_not_ge ‹_›)

/-- Lemma 10.7. The low-frequency mass comes from duality and the
high-frequency mass gains a positive power of viscosity. -/
theorem frequency_bound {f : Vec d → ℝ} {C B : ℝ}
    (hs : 0 < s) (hs' : s ≤ 1) (hst : s < t)
    (hν : 0 < ν) (hν' : ν ≤ 1) (hκ : 0 < κ) (hC : 0 ≤ C)
    (hcoarse : HasSobolevNormLE t f B)
    (hdual : ∀ (g : WholeL2 d) (A : ℝ), HasSobolevNormLE (-t) (⇑g) A →
      (∫ x, g x * f x) ^ 2 ≤ C * (A ^ 2 + ν ^ κ * ‖g‖ ^ 2))
    {D : ℝ} (hD : ν ^ (κ * (t - s) / (2 * s)) * B ≤ D) :
    HasSobolevNormLE s f (Real.sqrt (3 * C + D ^ 2)) := by
  obtain ⟨u, v, hu, hv, hB⟩ := hcoarse
  obtain ⟨m, hm, he, hp, hr, ht, hsplit⟩ := cutoff (d := d) hs hs' hst hν hν' hκ
  obtain ⟨hi, hlow⟩ := restricted_duality hu hC (by positivity : 0 < ν ^ κ) hdual m hm he hp hr ht
  obtain ⟨hj, hhigh⟩ := weighted_integral hv
  let a := ν ^ (κ * (t - s) / (2 * s))
  refine sobolev_of_majorant hu (hi.add (hj.const_mul (a ^ 2))) ?_ (Real.sqrt_nonneg _) ?_
  · filter_upwards with x
    simp only [Pi.add_apply, ← mul_assoc]
    simpa only [add_mul] using mul_le_mul_of_nonneg_right (hsplit x) (sq_nonneg ‖𝓕 u x‖)
  · simp only [Pi.add_apply]
    rw [integral_add hi (hj.const_mul (a ^ 2)), integral_const_mul, hhigh, ← mul_pow,
      Real.sq_sqrt (by positivity)]
    have ha : 0 ≤ a := by unfold a; positivity
    have h := (mul_le_mul_of_nonneg_left hB ha).trans hD
    exact add_le_add hlow (pow_le_pow_left₀ (mul_nonneg ha (norm_nonneg _)) h 2)

end SpontaneousStochasticity.CurrentResults.Frequencies
