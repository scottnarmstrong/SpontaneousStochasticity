module

public import SpontaneousStochasticity.Statements.Defs.Yaglom.DilatedWindow
public import SpontaneousStochasticity.Statements.Defs.Yaglom.EVec
public import SpontaneousStochasticity.Statements.Defs.AnchoredStream
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Algsuperdiff.Section5.Support.ShellPerturbation

/-! # Decay of the stream multiplied by the derivative of an expanding window -/

public section

namespace SpontaneousStochasticity.Deductions.Mass

open Homogenization TopologicalSpace Set Yaglom
open scoped Distributions Matrix.Norms.Elementwise

variable {d : ℕ}
local notation "E" => EVec d

/-- Absorbing the logarithmic increment loss at any smaller positive order. -/
theorem logarithmic_loss {gamma beta : ℝ} (hb : beta < gamma) {r : ℝ}
    (hr : 0 < r) :
    r ^ gamma * Real.sqrt (Real.log (1 / r)) ≤
      Real.sqrt (1 / (2 * (gamma - beta))) * r ^ beta := by
  let a := 2 * (gamma - beta)
  have ha : 0 < a := by dsimp [a]; linarith
  have h := Real.log_le_rpow_div (by positivity : 0 ≤ 1 / r) ha
  calc
    _ ≤ r ^ gamma * Real.sqrt ((1 / r) ^ a / a) :=
      mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt h) (by positivity)
    _ = _ := by
      rw [div_eq_mul_inv, mul_comm ((1 / r) ^ a), Real.sqrt_mul (inv_nonneg.mpr ha.le),
        Real.sqrt_eq_rpow ((1 / r) ^ a), ← Real.rpow_mul (by positivity),
        one_div r, Real.inv_rpow hr.le, ← Real.rpow_neg hr.le, mul_left_comm,
        ← Real.rpow_add hr, one_div]
      congr 2 <;> dsimp [a] <;> ring

/-- The uniform Hölder bound for a scalar derivative of a rescaled window
times one stream entry. The estimates on the stream are in Euclidean coordinates. -/
theorem scaled_product_holder {gamma beta : ℝ} (hb : 0 < beta) (hbg : beta < gamma)
    (hb1 : beta ≤ 1) (k : E → ℝ) (Z : ℝ) (hZ : 0 ≤ Z)
    (hgrowth : ∀ x, ‖k x‖ ≤ Z * Real.sqrt (1 + ‖x‖))
    (hinc : ∀ T : ℝ, 1 ≤ T → ∀ x y, ‖x‖ < T → ‖y‖ < T →
      0 < ‖x - y‖ → ‖x - y‖ ≤ 1 / 2 →
      ‖k x - k y‖ ≤ Z * Real.sqrt (Real.log (2 + T)) *
        ‖x - y‖ ^ gamma * Real.sqrt (Real.log (1 / ‖x - y‖)))
    (g : E → ℝ) (M rho : ℝ) (hM : 0 ≤ M) (hrho : 1 ≤ rho)
    (hbound : ∀ x, ‖g x‖ ≤ M)
    (hlip : ∀ x y, ‖g x - g y‖ ≤ M * ‖x - y‖)
    (hsupp : ∀ x, g x ≠ 0 → ‖x‖ < rho) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (R : PosReal), 1 ≤ R.1 →
      let b := fun x => (R.1⁻¹ * g (R.1⁻¹ • x)) * k x
      (∀ x, ‖b x‖ ≤ C * (R.1⁻¹ * Real.sqrt R.1)) ∧
      ∀ x y, ‖b y - b x‖ ≤
        (C * (R.1⁻¹ * Real.sqrt R.1)) * ‖y - x‖ ^ beta := by
  let H := Z * Real.sqrt (rho + 3)
  let J := Real.sqrt (1 / (2 * (gamma - beta)))
  let C := 4 * M * H + M * H * J + M * H
  have hH : 0 ≤ H := by positivity
  have hJ : 0 ≤ J := Real.sqrt_nonneg _
  have hC : 0 ≤ C := by positivity
  refine ⟨C, hC, fun R hR => ?_⟩
  let t := R.1
  let T := (rho + 1) * t
  let a := fun x : E => t⁻¹ * g (t⁻¹ • x)
  let b := fun x => a x * k x
  have ht : 0 < t := R.2
  have ht1 : 1 ≤ t := hR
  have hi : 0 ≤ t⁻¹ := inv_nonneg.mpr ht.le
  have hi1 : t⁻¹ ≤ 1 := inv_le_one_of_one_le₀ ht1
  have hT : 1 ≤ T := by dsimp [T]; nlinarith
  have hsqrt : Real.sqrt (2 + T) ≤ Real.sqrt (rho + 3) * Real.sqrt t := by
    rw [← Real.sqrt_mul (by linarith : 0 ≤ rho + 3)]
    apply Real.sqrt_le_sqrt
    dsimp [T]
    nlinarith
  have hknorm (x : E) (hx : ‖x‖ < T) : ‖k x‖ ≤ H * Real.sqrt t := by
    calc
      _ ≤ Z * Real.sqrt (1 + ‖x‖) := hgrowth x
      _ ≤ Z * Real.sqrt (2 + T) := by gcongr; linarith
      _ ≤ Z * (Real.sqrt (rho + 3) * Real.sqrt t) :=
        mul_le_mul_of_nonneg_left hsqrt hZ
      _ = _ := by dsimp [H]; ring
  have ha (x : E) : ‖a x‖ ≤ t⁻¹ * M := by
    rw [show a x = t⁻¹ * g (t⁻¹ • x) from rfl, norm_mul, Real.norm_of_nonneg hi]
    gcongr
    exact hbound _
  have hasupp (x : E) (hx : a x ≠ 0) : ‖x‖ < rho * t := by
    have hg : g (t⁻¹ • x) ≠ 0 := by
      intro h; exact hx (by simp [a, h])
    have h := hsupp _ hg
    rw [norm_smul, Real.norm_of_nonneg hi, ← div_eq_inv_mul] at h
    exact (div_lt_iff₀ ht).mp h
  have hbnd (x : E) : ‖b x‖ ≤ M * H * (t⁻¹ * Real.sqrt t) := by
    by_cases hx : a x = 0
    · simp only [b, hx, zero_mul, norm_zero]
      positivity
    · have hxt : ‖x‖ < T := by
        have h := hasupp x hx
        dsimp [T]
        nlinarith
      rw [show b x = a x * k x from rfl, norm_mul]
      calc
        _ ≤ (t⁻¹ * M) * (H * Real.sqrt t) := by gcongr; exact ha x; exact hknorm x hxt
        _ = _ := by ring
  have hscale : 0 ≤ t⁻¹ * Real.sqrt t := by positivity
  have hC4 : 4 * M * H ≤ C := by dsimp [C]; nlinarith [mul_nonneg (mul_nonneg hM hH) hJ, mul_nonneg hM hH]
  change (∀ x, ‖b x‖ ≤ C * (t⁻¹ * Real.sqrt t)) ∧ _
  refine ⟨fun x => (hbnd x).trans (mul_le_mul_of_nonneg_right ?_ hscale), ?_⟩
  · nlinarith [mul_nonneg hM hH]
  have hlocal (x y : E) (hx : a x ≠ 0) (hd : 0 < ‖x - y‖) (hd2 : ‖x - y‖ ≤ 1 / 2) :
      ‖b x - b y‖ ≤ C * (t⁻¹ * Real.sqrt t) * ‖x - y‖ ^ beta := by
    have hxt : ‖x‖ < T := by
      have h := hasupp x hx
      dsimp [T]; nlinarith
    have hyt : ‖y‖ < T := by
      have h := norm_le_norm_sub_add y x
      rw [norm_sub_rev y x] at h
      have h' := hasupp x hx
      dsimp [T]; nlinarith
    have hlog := (Real.sqrt_le_sqrt (Real.log_le_self (by positivity : 0 ≤ 2 + T))).trans hsqrt
    have hk : ‖k x - k y‖ ≤ H * Real.sqrt t * J * ‖x - y‖ ^ beta := by
      calc
        _ ≤ Z * Real.sqrt (Real.log (2 + T)) *
            ‖x - y‖ ^ gamma * Real.sqrt (Real.log (1 / ‖x - y‖)) :=
          hinc T hT x y hxt hyt hd hd2
        _ = Z * Real.sqrt (Real.log (2 + T)) *
            (‖x - y‖ ^ gamma * Real.sqrt (Real.log (1 / ‖x - y‖))) := by ring
        _ ≤ Z * (Real.sqrt (rho + 3) * Real.sqrt t) * (J * ‖x - y‖ ^ beta) := by
          exact mul_le_mul (mul_le_mul_of_nonneg_left hlog hZ)
            (logarithmic_loss hbg hd) (by positivity) (by positivity)
        _ = _ := by dsimp [H]; ring
    have hdle : ‖x - y‖ ≤ ‖x - y‖ ^ beta := by
      nth_rw 1 [← Real.rpow_one ‖x-y‖]
      exact Real.rpow_le_rpow_of_exponent_ge hd (hd2.trans (by norm_num)) hb1
    have halip : ‖a x - a y‖ ≤ t⁻¹ * M * ‖x - y‖ ^ beta := by
      rw [show a x - a y = t⁻¹ * (g (t⁻¹ • x) - g (t⁻¹ • y)) by dsimp [a]; ring,
        norm_mul, Real.norm_of_nonneg hi]
      calc
        _ ≤ t⁻¹ * (M * ‖t⁻¹ • x - t⁻¹ • y‖) := by gcongr; exact hlip _ _
        _ = t⁻¹ * (M * (t⁻¹ * ‖x - y‖)) := by rw [← smul_sub, norm_smul, Real.norm_of_nonneg hi]
        _ ≤ t⁻¹ * (M * ‖x - y‖ ^ beta) := by
          gcongr
          exact (mul_le_of_le_one_left (norm_nonneg _) hi1).trans hdle
        _ = _ := by ring
    calc
      _ ≤ ‖a x‖ * ‖k x - k y‖ + ‖a x - a y‖ * ‖k y‖ := by
        rw [show b x - b y = a x * (k x - k y) + (a x - a y) * k y by dsimp [b]; ring]
        exact (norm_add_le _ _).trans_eq (by simp only [norm_mul])
      _ ≤ (t⁻¹ * M) * (H * Real.sqrt t * J * ‖x - y‖ ^ beta) +
          (t⁻¹ * M * ‖x - y‖ ^ beta) * (H * Real.sqrt t) := by
        exact add_le_add (mul_le_mul (ha _) hk (norm_nonneg _) (mul_nonneg hi hM))
          (mul_le_mul halip (hknorm _ hyt) (norm_nonneg _) (by positivity))
      _ = (M * H * J + M * H) * (t⁻¹ * Real.sqrt t) * ‖x - y‖ ^ beta := by ring
      _ ≤ _ := by
        gcongr
        dsimp [C]
        linarith [mul_nonneg hM hH]
  intro x y
  change ‖b y - b x‖ ≤ C * (t⁻¹ * Real.sqrt t) * ‖y - x‖ ^ beta
  by_cases hxy : y = x
  · subst y; simp [hb.ne']
  have hd : 0 < ‖y - x‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
  by_cases hs : ‖y - x‖ ≤ 1 / 2
  · by_cases hy : a y = 0
    · by_cases hx : a x = 0
      · simp only [b, hy, hx, zero_mul, sub_self, norm_zero]
        positivity
      · rw [norm_sub_rev (b y) (b x), norm_sub_rev y x]
        exact hlocal x y hx (by rwa [norm_sub_rev x y]) (by rwa [norm_sub_rev x y])
    · exact hlocal y x hy hd hs
  · have hl : (1 / 2 : ℝ) ≤ ‖y - x‖ ^ beta := by
      calc
        _ = (1 / 2 : ℝ) ^ (1 : ℝ) := by rw [Real.rpow_one]
        _ ≤ (1 / 2 : ℝ) ^ beta := Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) hb1
        _ ≤ _ := Real.rpow_le_rpow (by norm_num) (le_of_not_ge hs) hb.le
    calc
      _ ≤ ‖b y‖ + ‖b x‖ := norm_sub_le _ _
      _ ≤ M * H * (t⁻¹ * Real.sqrt t) + M * H * (t⁻¹ * Real.sqrt t) :=
        add_le_add (hbnd _) (hbnd _)
      _ = (4 * M * H) * (t⁻¹ * Real.sqrt t) * (1 / 2) := by ring
      _ ≤ _ := by gcongr

end SpontaneousStochasticity.Deductions.Mass
