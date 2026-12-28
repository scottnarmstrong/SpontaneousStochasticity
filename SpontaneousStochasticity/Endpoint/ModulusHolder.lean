module

public import SpontaneousStochasticity.Endpoint.ScaleAlgebra
public import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecificLimits.Normed

/-! # The dyadic logarithmic modulus implies every strictly lower Hölder modulus -/

public section

namespace SpontaneousStochasticity.Endpoint

variable {d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

/-- Bounded coefficients with the dyadic modulus in §10 have a global
Hölder bound at every positive exponent below `gamma`. -/
theorem exists_holder_bound_of_endpointModulus {gamma β : ℝ} (hβ : 0 < β) (hγ : β < gamma)
    (b : E → ℝ) (A B : ℝ) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hbound : ∀ x, ‖b x‖ ≤ B)
    (hmod : ∀ l x y, ‖x - y‖ ≤ (2 : ℝ)⁻¹ ^ l → ‖b x - b y‖ ≤ A * endpointModulus gamma l) :
    ∃ M : ℝ, 0 ≤ M ∧ (∀ x, ‖b x‖ ≤ M) ∧ (∀ x y, ‖b y - b x‖ ≤ M * ‖y - x‖ ^ β) := by
  let q : ℝ := (2 : ℝ) ^ (-(gamma - β))
  have hq₀ : 0 ≤ q := by dsimp [q]; positivity
  have hq : ‖q‖ < 1 := by
    rw [Real.norm_of_nonneg hq₀]
    exact Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  let a := fun n : ℕ => (1 + (n : ℝ)) * q ^ n
  have ha (n : ℕ) : 0 ≤ a n := by unfold a; positivity
  have has : Summable a := by
    unfold a
    simp only [add_mul, one_mul]
    exact (summable_geometric_of_norm_lt_one hq).add (by
      simpa only [pow_one] using summable_pow_mul_geometric_of_norm_lt_one 1 hq)
  let C := ∑' n, a n
  have hC : 0 ≤ C := tsum_nonneg ha
  have hscale (n : ℕ) : endpointModulus gamma n ≤ C * ((2 : ℝ)⁻¹ ^ n) ^ β := by
    have hroot : Real.sqrt (1 + (n : ℝ)) ≤ 1 + (n : ℝ) := by
      rw [Real.sqrt_eq_rpow]
      exact (Real.rpow_le_rpow_of_exponent_le (le_add_of_nonneg_right (Nat.cast_nonneg n))
        (by norm_num : (1 / 2 : ℝ) ≤ 1)).trans_eq (Real.rpow_one _)
    have hform : (2 : ℝ) ^ (-gamma * (n : ℝ)) = q ^ n * ((2 : ℝ)⁻¹ ^ n) ^ β := by
      rw [show (2 : ℝ)⁻¹ ^ n = (2 : ℝ) ^ (-(n : ℝ)) by
        rw [Real.rpow_neg (by norm_num), Real.rpow_natCast, inv_pow]]
      unfold q
      rw [← Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 2),
        ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
      congr 1
      ring
    calc
      _ ≤ (2 : ℝ) ^ (-gamma * (n : ℝ)) * (1 + (n : ℝ)) :=
        mul_le_mul_of_nonneg_left hroot (by positivity)
      _ = a n * ((2 : ℝ)⁻¹ ^ n) ^ β := by rw [hform]; unfold a; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (has.le_tsum n (fun n _ => ha n)) (by positivity)
  let M := 2 * B + A * C * (2 : ℝ) ^ β
  have hM : 0 ≤ M := by dsimp [M]; positivity
  refine ⟨M, hM, fun x => (hbound x).trans ?_, fun x y => ?_⟩
  · dsimp [M]
    linarith only [hB, show 0 ≤ A * C * (2 : ℝ) ^ β by positivity]
  let r := ‖y - x‖
  by_cases hr0 : r = 0
  · have hh : y = x := sub_eq_zero.mp (norm_eq_zero.mp hr0)
    subst y
    simpa only [sub_self, norm_zero] using mul_nonneg hM
      (Real.rpow_nonneg (by positivity : 0 ≤ ‖x - x‖) β)
  have hr : 0 < r := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hr0)
  by_cases h1 : r ≤ 1
  · obtain ⟨n, hlo, hhi⟩ := exists_nat_pow_near_of_lt_one hr h1
      (by norm_num : (0 : ℝ) < 2⁻¹) (by norm_num : (2 : ℝ)⁻¹ < 1)
    have hlo' : (2 : ℝ)⁻¹ ^ n ≤ 2 * r := by
      have hh := mul_le_mul_of_nonneg_left hlo.le (show 0 ≤ (2 : ℝ) by norm_num)
      rw [pow_succ, ← mul_assoc, mul_comm (2 : ℝ), mul_assoc,
        mul_inv_cancel₀ (by norm_num : (2 : ℝ) ≠ 0), mul_one] at hh
      exact hh
    calc
      _ ≤ A * endpointModulus gamma n := hmod n y x hhi
      _ ≤ A * (C * ((2 : ℝ)⁻¹ ^ n) ^ β) := mul_le_mul_of_nonneg_left (hscale n) hA
      _ ≤ A * (C * (2 * r) ^ β) := by
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hlo' hβ.le) hC) hA
      _ ≤ M * r ^ β := by
        rw [Real.mul_rpow (by norm_num) hr.le]
        unfold M
        rw [add_mul, ← mul_assoc, ← mul_assoc]
        exact le_add_of_nonneg_left (by positivity)
  · have hr' : 1 ≤ r := le_of_lt (lt_of_not_ge h1)
    calc
      _ ≤ 2 * B := (norm_sub_le _ _).trans ((add_le_add (hbound _) (hbound _)).trans_eq (two_mul _).symm)
      _ ≤ M := le_add_of_nonneg_right (by positivity)
      _ ≤ M * r ^ β := le_mul_of_one_le_right hM (Real.one_le_rpow hr' hβ.le)

end SpontaneousStochasticity.Endpoint
