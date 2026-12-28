module

public import SpontaneousStochasticity.Endpoint.ScaleAlgebra
public import SpontaneousStochasticity.Statements.Defs.AnchoredStream
import SpontaneousStochasticity.Modulus.StreamBounds
import Algsuperdiff.Section5.Support.ShellPerturbation
import SpontaneousStochasticity.Viscous.Data.Series
import Mathlib.Analysis.Calculus.ContDiff.RCLike

/-! # The critical dyadic modulus of a smoothly localized stream -/

public section

namespace SpontaneousStochasticity.Domain

open Endpoint Function Homogenization Set
open scoped Matrix.Norms.Elementwise

private theorem domain_endpoint_scale_bound {gamma r : ℝ} (hg : 0 < gamma) (hr : 0 < r)
    (n : ℕ) (h : r ≤ (2 : ℝ)⁻¹ ^ n) :
    r ^ gamma * Real.sqrt (Real.log (1 / r)) ≤
      (Real.sqrt (Real.log 2) + Real.sqrt (1 / gamma)) * endpointModulus gamma n := by
  let b := (2 : ℝ)⁻¹ ^ n
  let t := r / b
  have hb : 0 < b := by dsimp [b]; positivity
  have ht : 0 < t := div_pos hr hb
  have ht1 : t ≤ 1 := (div_le_one hb).mpr h
  have hbt : b * t = r := by dsimp only [t]; field_simp
  have hpow : b ^ gamma = (2 : ℝ) ^ (-gamma * (n : ℝ)) := by
    dsimp only [b]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity), Real.inv_rpow (by norm_num),
      ← Real.rpow_neg (by norm_num)]
    congr 1
    ring
  have hlogb : Real.log (1 / b) = (n : ℝ) * Real.log 2 := by
    dsimp only [b]
    rw [one_div, inv_pow, inv_inv, Real.log_pow]
  have hlogt : 0 ≤ Real.log (1 / t) :=
    Real.log_nonneg ((one_le_div ht).2 ht1)
  have hl : Real.log (1 / r) = (n : ℝ) * Real.log 2 + Real.log (1 / t) := by
    rw [← hbt, one_div, mul_inv, Real.log_mul (inv_ne_zero hb.ne') (inv_ne_zero ht.ne'),
      ← one_div b, ← one_div t, hlogb]
  have hln : 0 ≤ (n : ℝ) * Real.log 2 := by positivity
  have hsqrt : Real.sqrt (Real.log (1 / r)) ≤
      Real.sqrt ((n : ℝ) * Real.log 2) + Real.sqrt (Real.log (1 / t)) := by
    rw [hl]
    apply le_of_sq_le_sq _ (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
    rw [Real.sq_sqrt (add_nonneg hln hlogt), add_sq, Real.sq_sqrt hln, Real.sq_sqrt hlogt]
    nlinarith only [mul_nonneg (Real.sqrt_nonneg ((n : ℝ) * Real.log 2)) (Real.sqrt_nonneg (Real.log (1 / t)))]
  have hw : t ^ gamma * Real.sqrt (Real.log (1 / t)) ≤ Real.sqrt (1 / gamma) := by
    have hh := Real.log_le_rpow_div (by positivity : 0 ≤ 1 / t) hg
    calc
      _ ≤ t ^ gamma * Real.sqrt ((1 / t) ^ gamma / gamma) :=
        mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hh) (by positivity)
      _ = Real.sqrt (1 / gamma) * t ^ (gamma / 2) := by
        rw [div_eq_mul_inv ((1 / t) ^ gamma), mul_comm ((1 / t) ^ gamma),
          Real.sqrt_mul (inv_nonneg.mpr hg.le), Real.sqrt_eq_rpow ((1 / t) ^ gamma),
          ← Real.rpow_mul (by positivity), one_div t, Real.inv_rpow ht.le,
          ← Real.rpow_neg ht.le, mul_left_comm, ← Real.rpow_add ht, one_div gamma]
        congr 2
        ring
      _ ≤ _ := mul_le_of_le_one_right (Real.sqrt_nonneg _)
        (Real.rpow_le_one (by positivity) ht1 (by positivity))
  have hn : Real.sqrt ((n : ℝ) * Real.log 2) ≤
      Real.sqrt (Real.log 2) * Real.sqrt (1 + (n : ℝ)) := by
    rw [Real.sqrt_mul (Nat.cast_nonneg _), mul_comm]
    exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by linarith)) (Real.sqrt_nonneg _)
  have hz : 1 ≤ Real.sqrt (1 + (n : ℝ)) := by
    simpa only [Real.sqrt_one] using (Real.sqrt_le_sqrt (le_add_of_nonneg_right (Nat.cast_nonneg n) : (1 : ℝ) ≤ 1 + (n : ℝ)))
  calc
    _ ≤ b ^ gamma * (Real.sqrt ((n : ℝ) * Real.log 2) + Real.sqrt (1 / gamma)) := by
      have hf : r ^ gamma = b ^ gamma * t ^ gamma := by rw [← Real.mul_rpow hb.le ht.le, hbt]
      rw [hf, mul_assoc]
      apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg hb.le _)
      refine (mul_le_mul_of_nonneg_left hsqrt (Real.rpow_nonneg ht.le _)).trans ?_
      rw [mul_add]
      exact add_le_add (mul_le_of_le_one_left (Real.sqrt_nonneg _) (Real.rpow_le_one ht.le ht1 hg.le)) hw
    _ ≤ b ^ gamma * ((Real.sqrt (Real.log 2) + Real.sqrt (1 / gamma)) *
        Real.sqrt (1 + (n : ℝ))) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      rw [add_mul]
      exact add_le_add hn (le_mul_of_one_le_right (Real.sqrt_nonneg _) hz)
    _ = _ := by rw [hpow, endpointModulus]; ring

variable {d : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin d)

/-- Multiplying the anchored stream by any compact smooth cutoff gives
a bounded continuous coefficient with the critical dyadic modulus. -/
theorem domain_cutoff_stream_endpoint_modulus {gamma : ℝ}
    (hg : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32) (s : OmegaReg d gamma)
    (χ : E → ℝ) (hχ : ContDiff ℝ (⊤ : ℕ∞) χ) (hcs : HasCompactSupport χ) :
    let b (x : E) := χ x • anchoredStream hg s (WithLp.ofLp x)
    Continuous b ∧ ∃ A M : ℝ, 0 ≤ A ∧ 0 ≤ M ∧ (∀ x, ‖b x‖ ≤ M) ∧
      ∀ n : ℕ, ∀ x y, ‖x - y‖ ≤ (2 : ℝ)⁻¹ ^ n →
        ‖b x - b y‖ ≤ A * endpointModulus gamma n := by
  intro b
  let κ (x : E) := anchoredStream hg s (WithLp.ofLp x)
  have hκ : Continuous κ := (Viscous.anchoredStream_continuous hg s).comp (PiLp.continuous_ofLp 2 _)
  have hb : Continuous b := hχ.continuous.smul hκ
  have hbs : HasCompactSupport b := hcs.smul_right
  obtain ⟨B, hB⟩ := hbs.exists_bound_of_continuous hb
  let M := max B 0
  have hM : 0 ≤ M := le_max_right _ _
  have hbM (x : E) : ‖b x‖ ≤ M := (hB x).trans (le_max_left _ _)
  obtain ⟨N, hN⟩ := hcs.exists_bound_of_continuous hχ.continuous
  let N' := max N 0
  have hN₀ : 0 ≤ N' := le_max_right _ _
  obtain ⟨K, hK⟩ := hχ.lipschitzWith_of_hasCompactSupport hcs (by simp)
  obtain ⟨r, hr⟩ := hcs.isCompact.isBounded.subset_ball (0 : E)
  let R := max 1 (r + 2)
  have hR : 1 ≤ R := le_max_left _ _
  obtain ⟨Z, hZ, hsharp⟩ := Modulus.anchoredStream_quantitative_bounds hg
  obtain ⟨S, hS⟩ := s.2
  obtain ⟨hinc, hgrowth, _⟩ := hsharp s S hS
  have hκnorm (y : E) (hy : ‖y‖ < R) : ‖κ y‖ ≤ Z * S * Real.sqrt (1 + R) :=
    ((Algsuperdiff.Section5.Support.norm_le_matrixOperatorNorm _).trans (hgrowth (WithLp.ofLp y))).trans
      (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by
        change 1 + ‖y‖ ≤ 1 + R
        linarith only [hy])) (mul_nonneg hZ.le hS.1))
  let C := Z * S * Real.sqrt (Real.log (2 + R)) *
    (Real.sqrt (Real.log 2) + Real.sqrt (1 / gamma))
  have hC : 0 ≤ C := by positivity [hS.1]
  let A := 2 * M + N' * C + (K : ℝ) * (Z * S * Real.sqrt (1 + R))
  have hA : 0 ≤ A := by positivity [hS.1]
  refine ⟨hb, A, M, hA, hM, hbM, ?_⟩
  have hA2 : 2 * M ≤ A :=
    (le_add_of_nonneg_right (mul_nonneg hN₀ hC)).trans
      (le_add_of_nonneg_right (by positivity [hS.1]))
  intro n x y hxy
  rcases n with _ | n
  · have hh := (norm_sub_le (b x) (b y)).trans (add_le_add (hbM x) (hbM y))
    simpa only [endpointModulus, Nat.cast_zero, mul_zero, Real.rpow_zero, add_zero,
      Real.sqrt_one, mul_one] using hh.trans ((two_mul M).symm.le.trans hA2)
  let n' := n + 1
  let q := (2 : ℝ)⁻¹ ^ n'
  have hq : 0 < q := by dsimp [q]; positivity
  have hq2 : q ≤ 1 / 2 := by
    change (2 : ℝ)⁻¹ ^ (n + 1) ≤ 1 / 2
    rw [pow_succ]
    exact (mul_le_mul_of_nonneg_right
      (pow_le_one₀ (by norm_num) (by norm_num)) (by norm_num : (0 : ℝ) ≤ 2⁻¹)).trans_eq (by norm_num)
  have hmod : q ≤ endpointModulus gamma n' := by
    have he : q ^ gamma = (2 : ℝ) ^ (-gamma * (n' : ℝ)) := by
      dsimp only [q]
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity), Real.inv_rpow (by norm_num),
        ← Real.rpow_neg (by norm_num)]
      congr 1
      ring
    have h₁ : 1 ≤ Real.sqrt (1 + (n' : ℝ)) := by
      simpa only [Real.sqrt_one] using (Real.sqrt_le_sqrt (le_add_of_nonneg_right (Nat.cast_nonneg n') : (1 : ℝ) ≤ 1 + (n' : ℝ)))
    rw [endpointModulus, ← he]
    exact ((Real.rpow_one q).symm.le.trans
      (Real.rpow_le_rpow_of_exponent_ge hq (hq2.trans (by norm_num)) (hg.2.trans (by norm_num)))).trans
      (le_mul_of_one_le_right (by positivity) h₁)
  have hmod₀ : 0 ≤ endpointModulus gamma n' :=
    mul_nonneg (Real.rpow_nonneg (by norm_num) _) (Real.sqrt_nonneg _)
  by_cases he : x = y
  · rw [he, sub_self, norm_zero]
    exact mul_nonneg hA hmod₀
  have hlocal (p q' : E) (hp : χ p ≠ 0) (hpq : p ≠ q') (hsep : ‖p - q'‖ ≤ q) :
      ‖b p - b q'‖ ≤ A * endpointModulus gamma n' := by
    have hpball : p ∈ Metric.ball 0 r := hr (subset_closure hp)
    rw [Metric.mem_ball, dist_zero_right] at hpball
    have hpR : ‖p‖ < R := by dsimp [R]; linarith only [hpball, le_max_right (1 : ℝ) (r + 2)]
    have hqR : ‖q'‖ < R := by
      have hh := norm_le_norm_sub_add q' p
      rw [norm_sub_rev q' p] at hh
      dsimp [R]
      linarith only [hpball, hsep, hq2, hh, le_max_right (1 : ℝ) (r + 2)]
    have hd : 0 < ‖p - q'‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hpq)
    have hinc' : ‖κ p - κ q'‖ ≤ C * endpointModulus gamma n' := by
      have h := hinc R hR (WithLp.ofLp p) (WithLp.ofLp q') hpR hqR hd (hsep.trans hq2)
      have hh := (Algsuperdiff.Section5.Support.norm_le_matrixOperatorNorm _).trans h
      change ‖κ p - κ q'‖ ≤ Z * S * Real.sqrt (Real.log (2 + R)) *
        ‖p - q'‖ ^ gamma * Real.sqrt (Real.log (1 / ‖p - q'‖)) at hh
      rw [mul_assoc] at hh
      exact hh.trans ((mul_le_mul_of_nonneg_left (domain_endpoint_scale_bound hg.1 hd n' hsep)
        (by positivity [hS.1])).trans_eq (by dsimp only [C]; ring))
    have hlip : ‖χ p - χ q'‖ ≤ (K : ℝ) * ‖p - q'‖ := by
      simpa only [dist_eq_norm] using hK.dist_le_mul p q'
    have hcut := hlip.trans (mul_le_mul_of_nonneg_left (hsep.trans hmod) K.2)
    calc
      _ ≤ ‖χ p‖ * ‖κ p - κ q'‖ + ‖χ p - χ q'‖ * ‖κ q'‖ := by
        have hsplit : b p - b q' = χ p • (κ p - κ q') + (χ p - χ q') • κ q' := by
          change χ p • κ p - χ q' • κ q' = _
          rw [smul_sub, sub_smul]
          abel
        rw [hsplit]
        simpa only [norm_smul] using norm_add_le (χ p • (κ p - κ q')) ((χ p - χ q') • κ q')
      _ ≤ N' * (C * endpointModulus gamma n') +
          ((K : ℝ) * endpointModulus gamma n') * (Z * S * Real.sqrt (1 + R)) :=
        add_le_add (mul_le_mul ((hN _).trans (le_max_left _ _)) hinc' (norm_nonneg _) hN₀)
          (mul_le_mul hcut (hκnorm q' hqR) (norm_nonneg _) (mul_nonneg K.2 hmod₀))
      _ ≤ _ := by
        have hnon : 0 ≤ endpointModulus gamma n' := hmod₀
        calc
          _ = (N' * C + (K : ℝ) * (Z * S * Real.sqrt (1 + R))) * endpointModulus gamma n' := by ring
          _ ≤ A * endpointModulus gamma n' :=
            mul_le_mul_of_nonneg_right (by dsimp only [A]; linarith only [hM]) hnon
  by_cases hx : χ x = 0
  · by_cases hy : χ y = 0
    · change ‖χ x • κ x - χ y • κ y‖ ≤ _
      rw [hx, hy, zero_smul, zero_smul, sub_self, norm_zero]
      exact mul_nonneg hA hmod₀
    · rw [norm_sub_rev]
      exact hlocal y x hy (Ne.symm he) (by simpa only [norm_sub_rev] using hxy)
  · exact hlocal x y hx he hxy

end SpontaneousStochasticity.Domain
