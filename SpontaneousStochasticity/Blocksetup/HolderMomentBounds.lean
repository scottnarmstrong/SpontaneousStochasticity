module

public import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Function.LpSeminorm.SMul
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality

/-! # The Hölder moment exponents at the block scale -/

public section

namespace SpontaneousStochasticity.Blocksetup

open MeasureTheory
open scoped ENNReal

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

private theorem blocksetup_moment_product {p q r A B : ℝ} (h : p.HolderTriple q r)
    (hA : 0 ≤ A) {X Y : Ω → ℝ}
    (hX : eLpNorm X (ENNReal.ofReal p) μ ≤ ENNReal.ofReal A)
    (hY : eLpNorm Y (ENNReal.ofReal q) μ ≤ ENNReal.ofReal B) :
    eLpNorm (fun ω => X ω * Y ω) (ENNReal.ofReal r) μ ≤ ENNReal.ofReal (A * B) := by
  let : (ENNReal.ofReal p).HolderTriple (ENNReal.ofReal q) (ENNReal.ofReal r) := h.ennrealOfReal
  change eLpNorm (X • Y) _ μ ≤ _
  rw [ENNReal.ofReal_mul hA]
  exact (eLpNorm_smul_le_mul_eLpNorm_of_pos (p := ENNReal.ofReal p) (q := ENNReal.ofReal q)
    (ENNReal.ofReal_pos.mpr h.pos')).trans (mul_le_mul' hX hY)

private theorem blocksetup_moment_const_mul {p A C : ℝ} {X : Ω → ℝ}
    (hC : 0 ≤ C) (hX : eLpNorm X (ENNReal.ofReal p) μ ≤ ENNReal.ofReal A) :
    eLpNorm (fun ω => C * X ω) (ENNReal.ofReal p) μ ≤ ENNReal.ofReal (C * A) := by
  change eLpNorm (C • X) _ μ ≤ _
  rw [eLpNorm_const_smul, Real.enorm_eq_ofReal hC, ENNReal.ofReal_mul hC]
  exact mul_le_mul_right hX _

private theorem blocksetup_moment_one_add [IsProbabilityMeasure μ] {p A : ℝ} (hp : 1 ≤ p)
    (hA : 0 ≤ A) {X : Ω → ℝ} (hX : eLpNorm X (ENNReal.ofReal p) μ ≤ ENNReal.ofReal A) :
    eLpNorm (fun ω => 1 + X ω) (ENNReal.ofReal p) μ ≤ ENNReal.ofReal (1 + A) := by
  let q := ENNReal.ofReal p
  have hq : 1 ≤ q := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal hp
  change eLpNorm ((fun _ : Ω => (1 : ℝ)) + X) q μ ≤ _
  refine (eLpNorm_add_le hq).trans ?_
  rw [eLpNorm_const 1 (zero_lt_one.trans_le hq).ne' (IsProbabilityMeasure.ne_zero μ),
    measure_univ, ENNReal.one_rpow, mul_one, ENNReal.ofReal_add zero_le_one hA, ENNReal.ofReal_one]
  simpa only [Real.enorm_eq_ofReal zero_le_one, ENNReal.ofReal_one] using add_le_add_right hX 1

private theorem blocksetup_moment_rpow {p k B : ℝ} {X : Ω → ℝ} (hk : 0 < k) (hB : 0 ≤ B)
    (hX0 : ∀ ω, 0 ≤ X ω)
    (hX : eLpNorm X (ENNReal.ofReal (p * k)) μ ≤ ENNReal.ofReal B) :
    eLpNorm (fun ω => X ω ^ k) (ENNReal.ofReal p) μ ≤ ENNReal.ofReal (B ^ k) := by
  have hm := (memLp_iff.mpr (hX.trans_lt ENNReal.ofReal_lt_top)).aestronglyMeasurable
  have he (ω : Ω) : X ω = ‖X ω‖ := (Real.norm_of_nonneg (hX0 ω)).symm
  calc
    _ = eLpNorm (fun ω => ‖X ω‖ ^ k) (ENNReal.ofReal p) μ :=
      congrArg (fun f => eLpNorm f (ENNReal.ofReal p) μ) (funext fun ω => congrArg (· ^ k) (he ω))
    _ = eLpNorm X (ENNReal.ofReal (p * k)) μ ^ k := by
      rw [eLpNorm_norm_rpow X hm hk, ENNReal.ofReal_mul' hk.le]
    _ ≤ _ := by
      rw [← ENNReal.ofReal_rpow_of_nonneg hB hk.le]
      exact ENNReal.rpow_le_rpow hX hk.le

/-- The order-64 energy and inverse ellipticity moments give an order-32
moment of the normalized oscillation bound. -/
theorem blocksetup_coarse_oscillation_moment {L D : Ω → ℝ} {A B : ℝ} (hA : 0 ≤ A)
    (hL0 : ∀ ω, 0 ≤ L ω) (hL : eLpNorm L 32 μ ≤ ENNReal.ofReal A)
    (hD : eLpNorm D 64 μ ≤ ENNReal.ofReal B) :
    eLpNorm (fun ω => Real.sqrt (L ω) * D ω) 32 μ ≤ ENNReal.ofReal (Real.sqrt A * B) := by
  have hSqrt := blocksetup_moment_rpow (p := 64) (k := 1 / 2)
    (by norm_num) hA hL0 (by simpa only [show (64 : ℝ) * (1 / 2) = 32 by norm_num,
      ENNReal.ofReal_ofNat] using hL)
  simp only [← Real.sqrt_eq_rpow] at hSqrt
  have he : (64 : ℝ).HolderTriple 64 32 := by norm_num [Real.holderTriple_iff]
  simpa only [ENNReal.ofReal_ofNat] using
    blocksetup_moment_product he (Real.sqrt_nonneg A) hSqrt
      (show eLpNorm D (ENNReal.ofReal 64) μ ≤ _ by simpa only [ENNReal.ofReal_ofNat] using hD)

/-- A fixed finite moment of the depth factor and of the skew gauge gives
the order-96 moment of the perturbative multiplier. -/
theorem blocksetup_holder_prefactor_moment [IsProbabilityMeasure μ]
    {C A B : ℝ} (hC : 0 < C) (hA : 0 ≤ A) (hB : 0 ≤ B) {Z H : Ω → ℝ}
    (hZ0 : ∀ ω, 0 ≤ Z ω) (hH0 : ∀ ω, 0 ≤ H ω)
    (hZ : eLpNorm Z (ENNReal.ofReal (max 192 (2 * max 1 (192 * C)))) μ ≤ ENNReal.ofReal A)
    (hH : eLpNorm H (ENNReal.ofReal (2 * max 1 (192 * C))) μ ≤ ENNReal.ofReal B) :
    eLpNorm (fun ω => C * (1 + Z ω * H ω) ^ C * Z ω) 96 μ ≤
      ENNReal.ofReal (C * ((1 + A * B) ^ C * A)) := by
  let r := max 1 (192 * C)
  have hr : 1 ≤ r := le_max_left _ _
  have hr0 : 0 < r := zero_lt_one.trans_le hr
  have hCexp : 192 * C ≤ r := le_max_right _ _
  have hZr : eLpNorm Z (ENNReal.ofReal (2 * r)) μ ≤ ENNReal.ofReal A :=
    (eLpNorm_le_eLpNorm_of_exponent_le (ENNReal.ofReal_le_ofReal (le_max_right _ _))).trans hZ
  have hZ192 : eLpNorm Z (ENNReal.ofReal 192) μ ≤ ENNReal.ofReal A :=
    (eLpNorm_le_eLpNorm_of_exponent_le (ENNReal.ofReal_le_ofReal (le_max_left _ _))).trans hZ
  have he : (2 * r).HolderTriple (2 * r) r := by
    exact ⟨by field_simp [hr0.ne']; norm_num, by positivity, by positivity⟩
  have hZH := blocksetup_moment_product he hA hZr hH
  have hx : eLpNorm (fun ω => 1 + Z ω * H ω) (ENNReal.ofReal r) μ ≤ ENNReal.ofReal (1 + A * B) :=
    blocksetup_moment_one_add hr (mul_nonneg hA hB) hZH
  have hx' := (eLpNorm_le_eLpNorm_of_exponent_le (ENNReal.ofReal_le_ofReal hCexp)).trans hx
  have hpos (ω : Ω) : 0 ≤ 1 + Z ω * H ω := add_nonneg zero_le_one (mul_nonneg (hZ0 ω) (hH0 ω))
  have hk := blocksetup_moment_rpow hC (add_nonneg zero_le_one (mul_nonneg hA hB)) hpos hx'
  have he' : (192 : ℝ).HolderTriple 192 96 := by norm_num [Real.holderTriple_iff]
  have hprod := blocksetup_moment_product he' (Real.rpow_nonneg (by positivity) C) hk hZ192
  have hmult := blocksetup_moment_const_mul hC.le hprod
  have heq (ω : Ω) : C * ((1 + Z ω * H ω) ^ C * Z ω) = C * (1 + Z ω * H ω) ^ C * Z ω :=
    (mul_assoc _ _ _).symm
  simpa only [heq, ENNReal.ofReal_ofNat] using hmult

/-- The order-32 oscillation and order-96 multiplier give the required
order-24 product bound, with the original oscillation retained in the sum. -/
theorem blocksetup_holder_total_moment [IsProbabilityMeasure μ] {P O : Ω → ℝ}
    {A B : ℝ} (hA : 0 ≤ A) (hP : eLpNorm P 96 μ ≤ ENNReal.ofReal A)
    (hO : eLpNorm O 32 μ ≤ ENNReal.ofReal B) :
    eLpNorm (fun ω => (P ω + 1) * O ω) 24 μ ≤ ENNReal.ofReal ((1 + A) * B) := by
  have hP' : eLpNorm P (ENNReal.ofReal 96) μ ≤ ENNReal.ofReal A := by
    simpa only [ENNReal.ofReal_ofNat] using hP
  have hp := blocksetup_moment_one_add (p := 96) (by norm_num) hA hP'
  have he : (96 : ℝ).HolderTriple 32 24 := by norm_num [Real.holderTriple_iff]
  have h := blocksetup_moment_product he (add_nonneg zero_le_one hA) hp
    (show eLpNorm O (ENNReal.ofReal 32) μ ≤ _ by simpa only [ENNReal.ofReal_ofNat] using hO)
  have heq : (fun ω => (P ω + 1) * O ω) = (fun ω => (1 + P ω) * O ω) :=
    funext fun ω => congrArg (· * O ω) (add_comm _ _)
  rw [heq]
  simpa only [ENNReal.ofReal_ofNat] using h

end SpontaneousStochasticity.Blocksetup
