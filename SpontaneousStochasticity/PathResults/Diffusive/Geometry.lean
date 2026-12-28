module

public import SpontaneousStochasticity.PathResults.Interfaces.Cubes

/-! # Triadic sides and the two displacement scales -/

public section

namespace SpontaneousStochasticity.PathResults.Diffusive

open Homogenization MarkovProcess MeasureTheory Set Gauss Viscous
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section5.Support
open scoped ENNReal NNReal

noncomputable section

variable {γ A a s R cstar ν : ℝ} {n : ℤ}

private theorem side_eq (n : ℤ) :
    (3 : ℝ)^n = 9 * (3 : ℝ)^(n-2) := by
  rw [zpow_sub₀ (by norm_num : (3 : ℝ) ≠ 0)]
  ring

private theorem next_eq (n : ℤ) :
    (3 : ℝ)^(n-1) = 3 * (3 : ℝ)^(n-2) := by
  rw [show n - 1 = 1 + (n - 2) by omega, zpow_add₀ (by norm_num : (3 : ℝ) ≠ 0), zpow_one]

/-- Squared lower side bound for the innermost cube. -/
theorem side_lower (hA : 1 ≤ A) (ha : 0 < a) (hs : 0 < s)
    (h : diffusiveSide γ A a s n) :
    A^2 * gaussianLogScale γ * (a*s) ≤ ((3 : ℝ)^(n-2))^2 := by
  have hl := gaussianLogScale_pos γ
  have hp := zero_lt_one.trans_le hA
  have hh := pow_le_pow_left₀ (by positivity) h.1 2
  rwa [mul_pow, mul_pow, Real.sq_sqrt hl.le, Real.sq_sqrt (by positivity)] at hh

/-- Squared upper side bound for the outermost cube. -/
theorem side_upper (ha : 0 < a) (hs : 0 < s) (h : diffusiveSide γ A a s n) :
    (3 : ℝ)^(2*n) ≤ (27*A)^2 * gaussianLogScale γ * (a*s) := by
  have hl := gaussianLogScale_pos γ
  have hh := pow_le_pow_left₀ (by positivity) h.2.le 2
  rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt hl.le, Real.sq_sqrt (by positivity)] at hh
  rw [mul_comm (2 : ℤ), zpow_mul, zpow_ofNat, side_eq n, mul_pow]
  linarith only [hh]

/-- The ratio of the prescribed outer side to the spreading length lies
in the range of the effective profile comparison. -/
theorem side_ratio (hg : 0 < γ ∧ γ ≤ 1/32) (hA : 1 ≤ A)
    (hR : 1 ≤ R) (hR' : R < 3) (hl : γ ≤ 2*(a*s)) (hu : a*s ≤ R^2)
    (hcut : 9 * (9*A * Real.sqrt (gaussianLogScale γ)) ≤ γ⁻¹)
    (h : diffusiveSide γ A a s n) :
    γ ≤ (3 : ℝ)^n / R ∧ (3 : ℝ)^n / R ≤ γ⁻¹ := by
  have hγ := hg.1
  have hp := zero_lt_one.trans_le hR
  have hpA := zero_lt_one.trans_le hA
  have hL : 1 ≤ A * Real.sqrt (gaussianLogScale γ) :=
    one_le_mul_of_one_le_of_one_le hA (Real.one_le_sqrt.mpr (gaussianLogScale_ge_one γ))
  have hs : γ ≤ Real.sqrt (a*s) := by
    apply Real.le_sqrt_of_sq_le
    nlinarith only [hl, hg.2, hγ]
  rw [side_eq n]
  constructor
  · rw [le_div_iff₀ hp]
    have ht := (hs.trans (le_mul_of_one_le_left (Real.sqrt_nonneg _) hL)).trans h.1
    nlinarith only [ht, hγ, hR']
  · rw [div_le_iff₀ hp]
    have ht : Real.sqrt (a*s) ≤ R := Real.sqrt_le_iff.mpr ⟨hp.le, hu⟩
    calc
      _ ≤ 9 * (3 * (A * Real.sqrt (gaussianLogScale γ) * R)) := by
        exact mul_le_mul_of_nonneg_left (h.2.le.trans (by gcongr)) (by norm_num)
      _ ≤ 9 * (9*A * Real.sqrt (gaussianLogScale γ)) * R := by
        have := Real.sqrt_nonneg (gaussianLogScale γ)
        linarith only [show 0 ≤ A * Real.sqrt (gaussianLogScale γ) * R by positivity]
      _ ≤ _ := by gcongr

private theorem anomalous {K L D : ℝ} (hγ : 0 < γ) (hγ' : γ < 1)
    (hK : 0 < K) (hL : 0 < L) (hs : 0 < s) (hR : 0 < R) (hD : 1 ≤ D)
    (hl : K * (D * R^γ * s) ≤ L^2) (hu : L ≤ K * R) :
    K ≤ D⁻¹ * (L ^ (2 - γ) / s) ^ (1 - γ)⁻¹ := by
  have hd := zero_lt_one.trans_le hD
  have he : 0 < 1 - γ := sub_pos.mpr hγ'
  have hu' : L^γ ≤ (K * D)^γ * R^γ := by
    rw [← Real.mul_rpow (by positivity) hR.le]
    exact Real.rpow_le_rpow hL.le (hu.trans (by gcongr; exact le_mul_of_one_le_right hK.le hD)) hγ.le
  have ht : (K * D) ^ (1 - γ) ≤ L ^ (2 - γ) / s := by
    rw [le_div_iff₀ hs, Real.rpow_sub hL, Real.rpow_two, le_div_iff₀ (by positivity)]
    calc
      _ ≤ (K * D) ^ (1 - γ) * s * ((K * D)^γ * R^γ) := by gcongr
      _ = K * (D * R^γ * s) := by
        rw [mul_assoc, mul_left_comm s, ← mul_assoc, ← Real.rpow_add (by positivity),
          sub_add_cancel, Real.rpow_one]
        ring
      _ ≤ _ := hl
  rw [inv_mul_eq_div, le_div_iff₀ hd]
  have hh := Real.rpow_le_rpow (by positivity) ht (inv_nonneg.mpr he.le)
  rwa [← Real.rpow_mul (by positivity), mul_inv_cancel₀ he.ne', Real.rpow_one] at hh

/-- Both branches of the exit exponent dominate the squared logarithmic
enlargement at level one below the prescribed scale. -/
theorem displacement_lower (hg : 0 < γ ∧ γ ≤ 1/32) (hgc : γ ≤ cstar)
    (hν : 0 < ν) (hν' : ν ≤ 1) (hA : 9 ≤ A) (hR : 1 ≤ R)
    (ha : a = Real.sqrt (cstar/γ) * R^γ) (hs : 0 < s) (hu : a*s ≤ R^2)
    (h : diffusiveSide γ A a s n) :
    A^2 * gaussianLogScale γ ≤ displacementMinScale ν cstar γ s (n-1) := by
  have hγ := hg.1
  have hD : 1 ≤ Real.sqrt (cstar/γ) := Real.one_le_sqrt.mpr ((one_le_div hγ).mpr hgc)
  have ha1 : 1 ≤ a := ha.symm ▸ one_le_mul_of_one_le_of_one_le hD (Real.one_le_rpow hR hγ.le)
  have ha0 := zero_lt_one.trans_le ha1
  have hpR := zero_lt_one.trans_le hR
  have hA1 : 1 ≤ A := by linarith
  have hpA := zero_lt_one.trans_le hA1
  have hℓ := gaussianLogScale_pos γ
  let K := A^2 * gaussianLogScale γ
  have hK : 0 < K := by unfold K; positivity
  have hl : K * (a*s) ≤ ((3 : ℝ)^(n-1))^2 := by
    rw [next_eq, mul_pow]
    exact (side_lower hA1 ha0 hs h).trans
      (le_mul_of_one_le_left (sq_nonneg _) (by norm_num))
  have hu' : (3 : ℝ)^(n-1) ≤ K * R := by
    let x := A * Real.sqrt (gaussianLogScale γ)
    have hx : 9 ≤ x := hA.trans (le_mul_of_one_le_right hpA.le
      (Real.one_le_sqrt.mpr (gaussianLogScale_ge_one γ)))
    have hx' : K = x^2 := by unfold x K; rw [mul_pow, Real.sq_sqrt hℓ.le]
    have hs' := Real.sqrt_le_iff.mpr ⟨hpR.le, hu⟩
    rw [next_eq, hx']
    calc
      _ ≤ 3 * (3 * (x * R)) := by
        exact mul_le_mul_of_nonneg_left (h.2.le.trans (by unfold x; gcongr)) (by norm_num)
      _ = 9 * x * R := by ring
      _ ≤ x^2 * R := mul_le_mul_of_nonneg_right (by nlinarith only [hx]) hpR.le
  unfold displacementMinScale
  refine le_min ?_ ?_
  · rw [mul_comm (2 : ℤ), zpow_mul, zpow_ofNat, le_div_iff₀ (by positivity)]
    exact (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (hν'.trans ha1) hs.le) hK.le).trans hl
  · rw [← Real.sqrt_eq_rpow, show cstar⁻¹ * γ = (cstar / γ)⁻¹ by
          rw [div_eq_mul_inv, mul_inv, inv_inv], Real.sqrt_inv]
    rw [ha] at hl
    exact anomalous hγ (by linarith only [hg.2]) hK (by positivity) hs hpR hD hl hu'

end

end SpontaneousStochasticity.PathResults.Diffusive
