module

public import SpontaneousStochasticity.Interfaces.Current
public import Algsuperdiff.Section4.Support.Dirichlet
import SpontaneousStochasticity.Modulus.StreamBounds
import Algsuperdiff.Section5.Support.VecGauge
import SpontaneousStochasticity.Viscous.Data.Series
import Mathlib.Analysis.Calculus.ContDiff.RCLike

/-! # The stream times a scalar current test -/

public section

namespace SpontaneousStochasticity.Current

open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section4.Support Homogenization
open Homogenization.Book.Ch02 MeasureTheory TopologicalSpace
open scoped Distributions

private theorem current_log_modulus_le {gamma beta r : ℝ} (h : beta < gamma) (hr : 0 < r) :
    r ^ gamma * Real.sqrt (Real.log (1 / r)) ≤
      Real.sqrt (1 / (2 * (gamma - beta))) * r ^ beta := by
  let delta := 2 * (gamma - beta)
  have hd : 0 < delta := by dsimp [delta]; positivity
  have hh := Real.sqrt_le_sqrt (Real.log_le_rpow_div (x := 1 / r) (by positivity) hd)
  rw [Real.sqrt_div (Real.rpow_nonneg (by positivity) _), one_div, Real.inv_rpow hr.le, ← Real.rpow_neg hr.le,
    Real.sqrt_eq_rpow (r ^ (-delta)), ← Real.rpow_mul hr.le] at hh
  have ht := mul_le_mul_of_nonneg_left hh (Real.rpow_nonneg hr.le gamma)
  have he : gamma + -delta * (1 / 2 : ℝ) = beta := by dsimp [delta]; ring
  calc
    _ ≤ r ^ gamma * (r ^ (-delta * (1 / 2 : ℝ)) / Real.sqrt delta) := by simpa only [one_div] using ht
    _ = r ^ beta / Real.sqrt delta := by
      rw [← mul_div_assoc, ← Real.rpow_add hr, he]
    _ = _ := by
      change r ^ beta / Real.sqrt delta = Real.sqrt (1 / delta) * r ^ beta
      rw [Real.sqrt_div zero_le_one, Real.sqrt_one, one_div, mul_comm, ← div_eq_mul_inv]

/-- Multiplication of a smooth compact test by one row of the representative
stream gives a compactly supported field that is Hölder for every positive
exponent strictly below the stream exponent. -/
theorem current_streamTest_holder {d : ℕ} {gamma beta : ℝ}
    (hg : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32) (hb : 0 < beta) (hbg : beta < gamma)
    (j : OmegaReg d gamma) (i : Fin d) (psi : 𝓓((⊤ : Opens (Vec d)), ℝ)) :
    let W := fun x : Vec d => fun k : Fin d => anchoredStream hg j x i k * psi x
    Continuous W ∧ HasCompactSupport W ∧
      ∃ K : ℝ, 0 ≤ K ∧ HolderSeminormBoundOn Set.univ beta K W := by
  intro W
  have hcont : Continuous W := by
    apply continuous_pi
    intro k
    exact ((Viscous.anchoredStream_continuous hg j).matrix_elem i k).mul psi.contDiff.continuous
  have hcompact : HasCompactSupport W := by
    apply psi.hasCompactSupport.mono
    intro x hx hzero
    apply hx
    funext k
    change anchoredStream hg j x i k * psi x = 0
    rw [hzero, mul_zero]
  obtain ⟨A, hA⟩ := j.2
  obtain ⟨C, hC, hstream⟩ := Modulus.anchoredStream_quantitative_bounds hg
  obtain ⟨lip, hlip⟩ := psi.contDiff.lipschitzWith_of_hasCompactSupport
    psi.hasCompactSupport (by simp)
  obtain ⟨supPsi, hsupPsi⟩ := psi.hasCompactSupport.exists_bound_of_continuous psi.contDiff.continuous
  obtain ⟨supW, hsupW⟩ := hcompact.exists_bound_of_continuous hcont
  obtain ⟨R, hR⟩ := psi.hasCompactSupport.isCompact.isBounded.subset_ball (0 : Vec d)
  let c := Real.sqrt (d : ℝ)
  have hvc (z : Vec d) : vecNorm z ≤ c * ‖z‖ :=
    Algsuperdiff.Section5.Support.vecNorm_le_sqrt_dim_mul_norm z
  let big := 1 + c * (|R| + 1)
  have hbig : 1 ≤ big := le_add_of_nonneg_right (by positivity)
  have hA0 : 0 ≤ A := hA.1
  let M := C * A * Real.sqrt (1 + big)
  let K0 := C * A * Real.sqrt (Real.log (2 + big)) *
    Real.sqrt (1 / (2 * (gamma - beta))) * c ^ beta
  have hM : 0 ≤ M := by dsimp [M]; positivity
  have hK0 : 0 ≤ K0 := by dsimp [K0]; positivity
  let threshold := (1 / 2 : ℝ) / max 1 c
  have hthreshold : 0 < threshold := div_pos (by norm_num)
    (lt_of_lt_of_le zero_lt_one (le_max_left ..))
  let K := K0 * max supPsi 0 + M * (lip : ℝ) + 2 * max supW 0 / threshold ^ beta
  refine ⟨hcont, hcompact, K, by dsimp [K]; positivity, ?_⟩
  have hsmall {x y : Vec d} (hx : psi x ≠ 0) (hxy : ‖x - y‖ ≤ 1) :
      vecNorm x < big ∧ vecNorm y < big := by
    have hxr := mem_ball_zero_iff.mp (hR (subset_closure hx))
    have hyr : ‖y‖ ≤ |R| + 1 := calc
      ‖y‖ ≤ ‖y - x‖ + ‖x‖ := norm_le_norm_sub_add _ _
      _ ≤ |R| + 1 := by rw [norm_sub_rev]; linarith only [hxy, hxr, le_abs_self R]
    have hxr' : ‖x‖ ≤ |R| + 1 := by linarith only [hxr, le_abs_self R]
    refine ⟨?_, ?_⟩
    · exact ((hvc x).trans
        (mul_le_mul_of_nonneg_left hxr' (Real.sqrt_nonneg _))).trans_lt (by dsimp [big]; linarith)
    · exact ((hvc y).trans
        (mul_le_mul_of_nonneg_left hyr (Real.sqrt_nonneg _))).trans_lt (by dsimp [big]; linarith)
  have hcoef {x : Vec d} (hx : vecNorm x < big) (k : Fin d) :
      |anchoredStream hg j x i k| ≤ M := by
    exact (abs_entry_le_matrixOperatorNorm _ i k).trans
      ((hstream j A hA).2.1 x |>.trans
        (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (add_le_add_right hx.le 1)) (by positivity)))
  have hloc {x y : Vec d} (hx : vecNorm x < big) (hy : vecNorm y < big)
      (hs : vecNorm (x - y) ≤ 1 / 2) (k : Fin d) :
      |anchoredStream hg j x i k - anchoredStream hg j y i k| ≤ K0 * ‖x - y‖ ^ beta := by
    by_cases hz : x = y
    · subst y
      simp only [sub_self, abs_zero, norm_zero, Real.zero_rpow hb.ne', mul_zero, le_refl]
    have hr : 0 < vecNorm (x - y) := lt_of_lt_of_le (norm_pos_iff.mpr (sub_ne_zero.mpr hz))
      (ShellField.norm_vec_le_vecNorm _)
    have h := (hstream j A hA).1 big hbig x y hx hy hr hs
    have hnorm := hvc (x - y)
    calc
      _ ≤ matrixOperatorNorm (anchoredStream hg j x - anchoredStream hg j y) :=
        abs_entry_le_matrixOperatorNorm _ i k
      _ ≤ _ := h
      _ ≤ (C * A * Real.sqrt (Real.log (2 + big))) *
          (Real.sqrt (1 / (2 * (gamma - beta))) * vecNorm (x - y) ^ beta) := by
        rw [mul_assoc (C * A * Real.sqrt (Real.log (2 + big)))]
        exact mul_le_mul_of_nonneg_left (current_log_modulus_le hbg hr) (by positivity)
      _ ≤ K0 * ‖x - y‖ ^ beta := by
        have hpow := Real.rpow_le_rpow hr.le hnorm hb.le
        rw [Real.mul_rpow (Real.sqrt_nonneg _) (norm_nonneg _)] at hpow
        let D := C * A * Real.sqrt (Real.log (2 + big)) * Real.sqrt (1 / (2 * (gamma - beta)))
        calc
          _ = D * vecNorm (x - y) ^ beta := by dsimp only [D]; ring
          _ ≤ D * (c ^ beta * ‖x - y‖ ^ beta) :=
            mul_le_mul_of_nonneg_left hpow (by dsimp only [D]; positivity)
          _ = _ := by dsimp only [K0, D]; ring
  have hmedium {x y : Vec d} (hx : psi x ≠ 0) (hxy : vecNorm (x - y) ≤ 1 / 2) :
      ‖W x - W y‖ ≤ K * ‖x - y‖ ^ beta := by
    have hdist : ‖x - y‖ ≤ 1 := (ShellField.norm_vec_le_vecNorm _).trans (hxy.trans (by norm_num))
    obtain ⟨hx', hy'⟩ := hsmall hx hdist
    apply (pi_norm_le_iff_of_nonneg (by dsimp [K]; positivity)).mpr
    intro k
    change |anchoredStream hg j x i k * psi x - anchoredStream hg j y i k * psi y| ≤ _
    have hl : |psi x - psi y| ≤ (lip : ℝ) * ‖x - y‖ := by
      simpa only [dist_eq_norm, Real.norm_eq_abs] using hlip.dist_le_mul x y
    have hpsi : |psi x| ≤ max supPsi 0 := (hsupPsi x).trans (le_max_left ..)
    have hdeg : ‖x - y‖ ≤ ‖x - y‖ ^ beta := by
      simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge'
        (norm_nonneg _) hdist hb.le (by linarith only [hg.2, hbg] : beta ≤ 1)
    have hsplit : anchoredStream hg j x i k * psi x - anchoredStream hg j y i k * psi y =
        (anchoredStream hg j x i k - anchoredStream hg j y i k) * psi x +
          anchoredStream hg j y i k * (psi x - psi y) := by ring
    rw [hsplit]
    refine (abs_add_le ..).trans ?_
    rw [abs_mul, abs_mul]
    have h₁ := mul_le_mul (hloc hx' hy' hxy k) hpsi (abs_nonneg _) (by positivity)
    have h₂ := mul_le_mul (hcoef hy' k) (hl.trans (mul_le_mul_of_nonneg_left hdeg lip.2))
      (abs_nonneg _) hM
    refine (add_le_add h₁ h₂).trans ?_
    calc
      _ = (K0 * max supPsi 0 + M * (lip : ℝ)) * ‖x - y‖ ^ beta := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (by change _ ≤ _ + _; exact le_add_of_nonneg_right (by positivity))
        (Real.rpow_nonneg (norm_nonneg _) _)
  intro x _ y _
  by_cases hxy : vecNorm (x - y) ≤ 1 / 2
  · by_cases hx : psi x = 0
    · by_cases hy : psi y = 0
      · have hx0 : W x = 0 := funext fun k => by change _ * psi x = 0; rw [hx, mul_zero]
        have hy0 : W y = 0 := funext fun k => by change _ * psi y = 0; rw [hy, mul_zero]
        rw [hx0, hy0, sub_self, norm_zero]
        dsimp [K]
        positivity
      · rw [norm_sub_rev (W x) (W y), norm_sub_rev x y]
        apply hmedium hy
        simpa only [vecNorm, WithLp.toLp_sub, norm_sub_rev] using hxy
    · exact hmedium hx hxy
  · have hbnd : (1 / 2 : ℝ) / (max 1 c) ≤ ‖x - y‖ := by
      apply (div_le_iff₀ (lt_of_lt_of_le zero_lt_one (le_max_left ..))).mpr
      exact ((le_of_not_ge hxy).trans (hvc _)).trans
        (by
          rw [mul_comm c]
          exact mul_le_mul_of_nonneg_left (le_max_right ..) (norm_nonneg _))
    have hsupxy := (norm_sub_le (W x) (W y)).trans (add_le_add (hsupW x) (hsupW y))
    have hpow := Real.rpow_le_rpow hthreshold.le hbnd hb.le
    let B := 2 * max supW 0 / threshold ^ beta
    have hB : 0 ≤ B := by dsimp only [B]; positivity
    refine hsupxy.trans ?_
    calc
      supW + supW ≤ 2 * max supW 0 := by linarith only [le_max_left supW 0]
      _ = B * threshold ^ beta := by
        dsimp only [B]
        rw [div_mul_cancel₀ _ (Real.rpow_pos_of_pos hthreshold _).ne']
      _ ≤ B * ‖x - y‖ ^ beta := mul_le_mul_of_nonneg_left hpow hB
      _ ≤ K * ‖x - y‖ ^ beta :=
        mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by positivity))
          (Real.rpow_nonneg (norm_nonneg _) _)

end SpontaneousStochasticity.Current
