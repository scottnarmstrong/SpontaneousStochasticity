module

public import SpontaneousStochasticity.Riesz.ThreeLines
import Mathlib.MeasureTheory.Function.L1Space.Integrable

/-! # Denormalization of the scalar interpolation bound

Ported from IsotropicDrift@d432fc42e448244dbb5143eb474c716d49c50ddc: lean/IsotropicDrift/Proofs/GraphNodesB/l_rough_interpolate.lean
The bound is specialized to scalar functions and proved for an arbitrary operator and measure.
-/

public section

namespace SpontaneousStochasticity.Riesz

open MeasureTheory Set Filter
open scoped ENNReal

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

private theorem ae_eq_zero_of_integral_rpow_eq_zero {f : X → ℂ} {p : ℝ}
    (hp : 0 < p) (hf : MemLp f (ENNReal.ofReal p) μ) (h : (∫ x, ‖f x‖ ^ p ∂μ) = 0) :
    f =ᵐ[μ] 0 := by
  have hint : Integrable (fun x => ‖f x‖ ^ p) μ := by
    have := hf.integrable_norm_rpow (ENNReal.ofReal_pos.mpr hp).ne' ENNReal.ofReal_ne_top
    rwa [ENNReal.toReal_ofReal hp.le] at this
  have h0 := (integral_eq_zero_iff_of_nonneg
    (fun x => Real.rpow_nonneg (norm_nonneg _) _) hint).mp h
  filter_upwards [h0] with x hx
  exact norm_eq_zero.mp ((Real.rpow_eq_zero (norm_nonneg _) hp.ne').mp hx)

/-- The three lines estimate for arbitrary simple fields. -/
theorem riesz_threeLines_simple {M : ℝ} (hM : 0 < M) (T : Lp ℂ 2 μ →ₗ[ℂ] Lp ℂ 2 μ)
    {p q : ℝ} (hp : 2 ≤ p) (hpq : p ≤ q) (hq : 2 < q)
    (hT : ∀ r : ℝ, (r = 2 ∨ r = q) → ∀ G : Lp ℂ 2 μ,
      MemLp (⇑G) (ENNReal.ofReal r) μ →
      MemLp (⇑(T G)) (ENNReal.ofReal r) μ ∧
        lpNorm (⇑(T G)) (ENNReal.ofReal r) μ ≤ M * lpNorm (⇑G) (ENNReal.ofReal r) μ) {H K : SimpleFunc X ℂ} (hH : MemLp H 2 μ)
    (hK : MemLp K 2 μ) :
    ‖∫ x, T (hH.toLp _) x * K x ∂μ‖ ≤
      M * (∫ x, ‖H x‖ ^ p ∂μ) ^ (1 / p) *
        (∫ x, ‖K x‖ ^ (p / (p - 1)) ∂μ) ^ (1 / (p / (p - 1))) := by
  set p' : ℝ := p / (p - 1) with hp'
  have hp0 : 0 < p := by linarith only [hp]
  have hp'0 : 0 < p' := div_pos hp0 (by linarith only [hp])
  set a : ℝ := (∫ x, ‖H x‖ ^ p ∂μ) ^ (1 / p) with ha
  set b : ℝ := (∫ x, ‖K x‖ ^ p' ∂μ) ^ (1 / p') with hb
  have hHn : 0 ≤ ∫ x, ‖H x‖ ^ p ∂μ := integral_nonneg fun x => Real.rpow_nonneg (norm_nonneg _) _
  have hKn : 0 ≤ ∫ x, ‖K x‖ ^ p' ∂μ := integral_nonneg fun x => Real.rpow_nonneg (norm_nonneg _) _
  have ha0 : 0 ≤ a := Real.rpow_nonneg hHn _
  have hb0 : 0 ≤ b := Real.rpow_nonneg hKn _
  have hM0 : 0 ≤ M := hM.le
  rcases ha0.eq_or_lt with h | hapos
  · have h0 : (∫ x, ‖H x‖ ^ p ∂μ) = 0 :=
      (Real.rpow_eq_zero hHn (one_div_ne_zero hp0.ne')).mp (ha ▸ h.symm)
    have hz := ae_eq_zero_of_integral_rpow_eq_zero hp0 (riesz_simple_memLp hH) h0
    have hz' : hH.toLp _ = 0 := by
      rw [Lp.eq_zero_iff_ae_eq_zero]
      exact hH.coeFn_toLp.trans hz
    have hI : (∫ x, T (hH.toLp _) x * K x ∂μ) = 0 := by
      refine integral_eq_zero_of_ae ?_
      rw [hz', map_zero]
      filter_upwards [Lp.coeFn_zero ℂ 2 μ] with x hx
      rw [hx]
      simp
    rw [hI, norm_zero]
    exact mul_nonneg (mul_nonneg hM0 ha0) hb0
  rcases hb0.eq_or_lt with h | hbpos
  · have h0 : (∫ x, ‖K x‖ ^ p' ∂μ) = 0 :=
      (Real.rpow_eq_zero hKn (one_div_ne_zero hp'0.ne')).mp (hb ▸ h.symm)
    have hz := ae_eq_zero_of_integral_rpow_eq_zero hp'0 (riesz_simple_memLp hK) h0
    have hI : (∫ x, T (hH.toLp _) x * K x ∂μ) = 0 := by
      refine integral_eq_zero_of_ae ?_
      filter_upwards [hz] with x hx
      rw [hx]
      simp
    rw [hI, norm_zero]
    exact mul_nonneg (mul_nonneg hM0 ha0) hb0
  -- normalize
  let c : ℂ := ((a⁻¹ : ℝ) : ℂ)
  let e : ℂ := ((b⁻¹ : ℝ) : ℂ)
  have hH' : MemLp (H.map fun v => c • v) 2 μ := hH.const_smul c
  have hK' : MemLp (K.map fun v => e • v) 2 μ := hK.const_smul e
  have hnorm (F : SimpleFunc X ℂ) (r s : ℝ) (hr : 0 < r) (hs : 0 < s)
      (hsF : s = (∫ x, ‖F x‖ ^ r ∂μ) ^ (1 / r)) :
      (∫ x, ‖F.map (fun v => ((s⁻¹ : ℝ) : ℂ) • v) x‖ ^ r ∂μ) = 1 := by
    have hF0 : 0 ≤ ∫ x, ‖F x‖ ^ r ∂μ := integral_nonneg fun x => Real.rpow_nonneg (norm_nonneg _) _
    have hsr : s ^ r = ∫ x, ‖F x‖ ^ r ∂μ := by
      rw [hsF, one_div, Real.rpow_inv_rpow hF0 hr.ne']
    have h1 : ∀ x, ‖F.map (fun v => ((s⁻¹ : ℝ) : ℂ) • v) x‖ ^ r = (s ^ r)⁻¹ * ‖F x‖ ^ r := by
      intro x
      change ‖((s⁻¹ : ℝ) : ℂ) • F x‖ ^ r = _
      rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hs.le),
        Real.mul_rpow (inv_nonneg.mpr hs.le) (norm_nonneg _), Real.inv_rpow hs.le]
    simp only [h1]
    rw [integral_const_mul, ← hsr, inv_mul_cancel₀ (Real.rpow_pos_of_pos hs _).ne']
  have h := riesz_threeLines_normalized hM T hp hpq hq hT hH' hK' (hnorm H p a hp0 hapos ha)
    (hnorm K p' b hp'0 hbpos hb)
  have hLp : hH'.toLp _ = c • hH.toLp _ := by
    rw [← MemLp.toLp_const_smul]
    exact MemLp.toLp_congr _ _ (Eventually.of_forall fun x => rfl)
  have hI : (∫ x, T (hH'.toLp _) x * (K.map fun v => e • v) x ∂μ) =
      c * e * ∫ x, T (hH.toLp _) x * K x ∂μ := by
    rw [← integral_const_mul]
    refine integral_congr_ae ?_
    rw [hLp, map_smul]
    filter_upwards [Lp.coeFn_smul c (T (hH.toLp _))] with x hx
    rw [hx, Pi.smul_apply]
    change (c • T (hH.toLp _) x) * (e • K x) = _
    simp only [smul_eq_mul]
    ring
  rw [hI, norm_mul, norm_mul] at h
  have hc : ‖c‖ = a⁻¹ := by
    rw [Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hapos.le)]
  have he : ‖e‖ = b⁻¹ := by
    rw [Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hbpos.le)]
  rw [hc, he, ← mul_inv, inv_mul_le_iff₀ (mul_pos hapos hbpos)] at h
  exact h.trans_eq (by ring)

end SpontaneousStochasticity.Riesz
