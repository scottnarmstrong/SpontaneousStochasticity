module

public import SpontaneousStochasticity.Riesz.ThreeLinesSimple
public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.Analysis.Complex.Hadamard
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-! # Scalar interpolation between L² and Lᑫ

Ported from IsotropicDrift@d432fc42e448244dbb5143eb474c716d49c50ddc: lean/IsotropicDrift/Proofs/GraphNodesB/l_rough_thorin.lean
The operator and measure are parameters, with a common constant at the two endpoints.
-/

public section

namespace SpontaneousStochasticity.Riesz

open MeasureTheory Set Filter
open scoped ENNReal

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

/-- Three-lines interpolation for the pairing of normalized complex simple functions. -/
theorem riesz_threeLines_normalized {M : ℝ} (hM0 : 0 < M)
    (T : Lp ℂ 2 μ →ₗ[ℂ] Lp ℂ 2 μ)
    {p q : ℝ} (hp : 2 ≤ p) (hpq : p ≤ q) (hq : 2 < q)
    (hT : ∀ r : ℝ, (r = 2 ∨ r = q) → ∀ G : Lp ℂ 2 μ,
      MemLp (⇑G) (ENNReal.ofReal r) μ →
      MemLp (⇑(T G)) (ENNReal.ofReal r) μ ∧
        lpNorm (⇑(T G)) (ENNReal.ofReal r) μ ≤ M * lpNorm (⇑G) (ENNReal.ofReal r) μ)
    {H K : SimpleFunc X ℂ} (hH : MemLp H 2 μ)
    (hK : MemLp K 2 μ) (hH1 : (∫ x, ‖H x‖ ^ p ∂μ) = 1)
    (hK1 : (∫ x, ‖K x‖ ^ (p / (p - 1)) ∂μ) = 1) :
    ‖∫ x, T (hH.toLp _) x * K x ∂μ‖ ≤ M := by
  have hp0 : 0 < p := by linarith only [hp]
  have hq0 : 0 < q := by linarith only [hq]
  set p' : ℝ := p / (p - 1) with hp'
  set q' : ℝ := q / (q - 1) with hq'
  have hpc : p.HolderConjugate p' := Real.HolderConjugate.conjExponent (by linarith only [hp])
  have hqc : q.HolderConjugate q' := Real.HolderConjugate.conjExponent (by linarith only [hq])
  have hp'0 : 0 < p' := hpc.symm.pos
  have hq'0 : 0 < q' := hqc.symm.pos
  let α : ℂ → ℂ := fun z => (p : ℂ) * ((1 - z) / 2 + z / q)
  let β : ℂ → ℂ := fun z => (p' : ℂ) * ((1 - z) / 2 + z * (1 - (q : ℂ)⁻¹))
  have hαre (z : ℂ) : (α z).re = p * ((1 - z.re) / 2 + z.re / q) := by
    simp only [α, Complex.re_ofReal_mul, Complex.add_re, Complex.div_ofNat_re, Complex.sub_re,
      Complex.one_re, Complex.div_ofReal_re]
  have hβre (z : ℂ) : (β z).re = p' * ((1 - z.re) / 2 + z.re * (1 - q⁻¹)) := by
    have e : (1 - (q : ℂ)⁻¹) = ((1 - q⁻¹ : ℝ) : ℂ) := by push_cast; ring
    simp only [β, e, Complex.re_ofReal_mul, Complex.add_re, Complex.div_ofNat_re,
      Complex.sub_re, Complex.one_re, Complex.re_mul_ofReal]
  have hqinv : 0 < 1 - q⁻¹ := by
    have : q⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith only [hq])
    linarith only [this]
  have hαpos (z : ℂ) (h0 : 0 ≤ z.re) (h1 : z.re ≤ 1) : 0 < (α z).re := by
    rw [hαre]
    refine mul_pos hp0 ?_
    rcases h1.eq_or_lt with h | h
    · rw [h, sub_self, zero_div, zero_add]
      exact div_pos one_pos hq0
    · exact add_pos_of_pos_of_nonneg (div_pos (sub_pos.mpr h) two_pos) (div_nonneg h0 hq0.le)
  have hβpos (z : ℂ) (h0 : 0 ≤ z.re) (h1 : z.re ≤ 1) : 0 < (β z).re := by
    rw [hβre]
    refine mul_pos hp'0 ?_
    rcases h1.eq_or_lt with h | h
    · rw [h, sub_self, zero_div, zero_add, one_mul]
      exact hqinv
    · exact add_pos_of_pos_of_nonneg (div_pos (sub_pos.mpr h) two_pos)
        (mul_nonneg h0 hqinv.le)
  let Hz (z : ℂ) := H.map (rieszPow (α z))
  let Kz (z : ℂ) := K.map (rieszPow (β z))
  have hHz (z : ℂ) (r : ℝ≥0∞) : MemLp (Hz z) r μ :=
    riesz_simple_memLp_map hH _ (rieszPow_zero _)
  have hKz (z : ℂ) (r : ℝ≥0∞) : MemLp (Kz z) r μ :=
    riesz_simple_memLp_map hK _ (rieszPow_zero _)
  let Φ : ℂ → ℂ := fun z =>
    ∫ x, T ((hHz z 2).toLp _) x * Kz z x ∂μ
  let U (a : ℂ) : Lp ℂ 2 μ := (riesz_piece_memLp hH a).toLp _
  let v (b : ℂ) : X → ℂ := (K ⁻¹' {b}).indicator fun _ => (‖b‖ : ℂ)⁻¹ • b
  let Mab (a b : ℂ) : ℂ := ∫ x, T (U a) x * v b x ∂μ
  have hexp (z : ℂ) : Φ z = ∑ a ∈ H.range, ∑ b ∈ K.range,
      (‖a‖ : ℂ) ^ α z * (‖b‖ : ℂ) ^ β z * Mab a b :=
    rieszPow_pairing_expansion T hH hK (α z) (β z)
  -- differentiability and boundedness
  have hdiffpow (c : ℂ → ℂ) (hc : Differentiable ℂ c) (r : ℝ)
      (hcr : ∀ z : ℂ, 0 ≤ z.re → z.re ≤ 1 → 0 < (c z).re) :
      DiffContOnCl ℂ (fun z => (r : ℂ) ^ c z) (Complex.HadamardThreeLines.verticalStrip 0 1) := by
    rcases eq_or_ne r 0 with rfl | hr
    · have hz : EqOn (fun z => ((0 : ℝ) : ℂ) ^ c z) (fun _ => 0)
          (closure (Complex.HadamardThreeLines.verticalStrip 0 1)) := by
        intro z hz
        have hsub : closure (Complex.HadamardThreeLines.verticalStrip 0 1) ⊆
            Complex.re ⁻¹' Icc 0 1 :=
          closure_minimal (preimage_mono Ioo_subset_Icc_self)
            (isClosed_Icc.preimage Complex.continuous_re)
        have h := hsub hz
        have hne : c z ≠ 0 := fun h0 => by
          have := hcr z h.1 h.2
          rw [h0, Complex.zero_re] at this
          exact lt_irrefl _ this
        change ((0 : ℝ) : ℂ) ^ c z = 0
        rw [Complex.ofReal_zero, Complex.zero_cpow hne]
      exact ⟨(differentiableOn_const (0 : ℂ)).congr fun w hw => hz (subset_closure hw),
        continuousOn_const.congr hz⟩
    · have h : Differentiable ℂ fun z => (r : ℂ) ^ c z :=
        hc.const_cpow (Or.inl (by exact_mod_cast hr))
      exact h.diffContOnCl
  have hαd : Differentiable ℂ α := by
    unfold α
    fun_prop
  have hβd : Differentiable ℂ β := by
    unfold β
    fun_prop
  have hΦ : Φ = fun z => ∑ a ∈ H.range, ∑ b ∈ K.range,
      (‖a‖ : ℂ) ^ α z * (‖b‖ : ℂ) ^ β z * Mab a b := funext hexp
  have hdc : DiffContOnCl ℂ Φ (Complex.HadamardThreeLines.verticalStrip 0 1) := by
    have hterm (a b : ℂ) : DiffContOnCl ℂ
        (fun z => (‖a‖ : ℂ) ^ α z * (‖b‖ : ℂ) ^ β z * Mab a b)
        (Complex.HadamardThreeLines.verticalStrip 0 1) := by
      have h1 := hdiffpow α hαd ‖a‖ hαpos
      have h2 := hdiffpow β hβd ‖b‖ hβpos
      exact ⟨(h1.1.mul h2.1).mul_const _, (h1.2.mul h2.2).mul continuousOn_const⟩
    rw [hΦ]
    have hfin (s : Finset ℂ) (f : ℂ → ℂ → ℂ)
        (hf : ∀ a ∈ s, DiffContOnCl ℂ (f a) (Complex.HadamardThreeLines.verticalStrip 0 1)) :
        DiffContOnCl ℂ (fun z => ∑ a ∈ s, f a z)
          (Complex.HadamardThreeLines.verticalStrip 0 1) :=
      ⟨DifferentiableOn.fun_sum fun a ha => (hf a ha).1,
        continuousOn_finsetSum _ fun a ha => (hf a ha).2⟩
    exact hfin _ _ fun a _ => hfin _ _ fun b _ => hterm a b
  have hbdd : BddAbove ((norm ∘ Φ) '' Complex.HadamardThreeLines.verticalClosedStrip 0 1) := by
    have hpowbd (r : ℝ) (hr : 0 ≤ r) (c : ℂ → ℂ) (P : ℝ)
        (hc : ∀ z : ℂ, 0 ≤ z.re → z.re ≤ 1 → 0 < (c z).re ∧ (c z).re ≤ P) (z : ℂ)
        (h0 : 0 ≤ z.re) (h1 : z.re ≤ 1) : ‖(r : ℂ) ^ c z‖ ≤ max 1 r ^ P := by
      obtain ⟨hpos, hle⟩ := hc z h0 h1
      rcases hr.eq_or_lt with h | h
      · have hne : c z ≠ 0 := fun h0 => by
          rw [h0, Complex.zero_re] at hpos
          exact lt_irrefl _ hpos
        rw [← h, Complex.ofReal_zero, Complex.zero_cpow hne, norm_zero]
        exact Real.rpow_nonneg (le_max_of_le_left zero_le_one) _
      · rw [Complex.norm_cpow_eq_rpow_re_of_pos h]
        exact (Real.rpow_le_rpow h.le (le_max_right 1 r) hpos.le).trans
          (Real.rpow_le_rpow_of_exponent_le (le_max_left 1 r) hle)
    have hαle (z : ℂ) (h0 : 0 ≤ z.re) (h1 : z.re ≤ 1) :
        0 < (α z).re ∧ (α z).re ≤ p * 1 := by
      refine ⟨hαpos z h0 h1, ?_⟩
      rw [hαre]
      refine mul_le_mul_of_nonneg_left ?_ hp0.le
      have h2 : z.re / q ≤ z.re / 2 := div_le_div_of_nonneg_left h0 two_pos hq.le
      linarith only [h2]
    have hβle (z : ℂ) (h0 : 0 ≤ z.re) (h1 : z.re ≤ 1) :
        0 < (β z).re ∧ (β z).re ≤ p' * 1 := by
      refine ⟨hβpos z h0 h1, ?_⟩
      rw [hβre]
      refine mul_le_mul_of_nonneg_left ?_ hp'0.le
      have h2 : z.re * (1 - q⁻¹) ≤ z.re := mul_le_of_le_one_right h0
        (sub_le_self _ (inv_nonneg.mpr hq0.le))
      linarith only [h2, h1]
    refine ⟨∑ a ∈ H.range, ∑ b ∈ K.range,
      max 1 ‖a‖ ^ (p * 1) * max 1 ‖b‖ ^ (p' * 1) * ‖Mab a b‖, ?_⟩
    rintro _ ⟨z, hz, rfl⟩
    change ‖Φ z‖ ≤ _
    rw [hexp]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun a _ =>
      (norm_sum_le _ _).trans (Finset.sum_le_sum fun b _ => ?_))
    rw [norm_mul, norm_mul]
    refine mul_le_mul_of_nonneg_right (mul_le_mul
      (hpowbd ‖a‖ (norm_nonneg _) α _ hαle z hz.1 hz.2)
      (hpowbd ‖b‖ (norm_nonneg _) β _ hβle z hz.1 hz.2) (norm_nonneg _)
      (Real.rpow_nonneg (le_max_of_le_left zero_le_one) _)) (norm_nonneg _)
  -- the two boundary lines
  have hnorm (F : SimpleFunc X ℂ) (w : ℂ) (hw : w.re ≠ 0) (r s : ℝ)
      (hrs : w.re * r = s) :
      (∫ x, ‖F.map (rieszPow w) x‖ ^ r ∂μ) = ∫ x, ‖F x‖ ^ s ∂μ := by
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    change ‖rieszPow w (F x)‖ ^ r = _
    rw [norm_rieszPow hw, ← Real.rpow_mul (norm_nonneg _), hrs]
  have boundary (z : ℂ) (r s : ℝ) (hrs : r.HolderConjugate s) (hr : r = 2 ∨ r = q)
      (hz0 : 0 ≤ z.re) (hz1 : z.re ≤ 1) (ha : (α z).re * r = p)
      (hb : (β z).re * s = p') : ‖Φ z‖ ≤ M := by
    have hHn : (∫ x, ‖Hz z x‖ ^ r ∂μ) = 1 :=
      (hnorm H _ (hαpos z hz0 hz1).ne' r p ha).trans hH1
    have hKn : (∫ x, ‖Kz z x‖ ^ s ∂μ) = 1 :=
      (hnorm K _ (hβpos z hz0 hz1).ne' s p' hb).trans hK1
    let G := (hHz z 2).toLp (Hz z)
    have hG : MemLp (⇑G) (ENNReal.ofReal r) μ :=
      (hHz z _).ae_eq (hHz z 2).coeFn_toLp.symm
    obtain ⟨hTG, hTGnorm⟩ := hT r hr G hG
    have h := riesz_norm_integral_mul_le hrs hTG (hKz z (ENNReal.ofReal s))
    refine h.trans ?_
    rw [hKn, Real.one_rpow, mul_one]
    have repr {f : X → ℂ} (hf : MemLp f (ENNReal.ofReal r) μ) :
        lpNorm f (ENNReal.ofReal r) μ = (∫ x, ‖f x‖ ^ r ∂μ) ^ (1 / r) := by
      rw [lpNorm_eq_integral_norm_rpow_toReal (ENNReal.ofReal_pos.mpr hrs.pos).ne'
        ENNReal.ofReal_ne_top hf.aestronglyMeasurable, ENNReal.toReal_ofReal hrs.pos.le, one_div]
    have hGnorm : lpNorm (⇑G) (ENNReal.ofReal r) μ = 1 := by
      rw [show lpNorm (⇑G) (ENNReal.ofReal r) μ = lpNorm (Hz z) (ENNReal.ofReal r) μ from
        (congrArg ENNReal.toReal (eLpNorm_congr_ae (hHz z 2).coeFn_toLp)),
        repr (hHz z _), hHn, Real.one_rpow]
    rwa [repr hTG, hGnorm, mul_one] at hTGnorm
  have hline0 : ∀ z ∈ Complex.re ⁻¹' {0}, ‖Φ z‖ ≤ M := by
    intro z hz
    have hz0 : z.re = 0 := hz
    have ha : (α z).re * 2 = p := by rw [hαre, hz0]; ring
    have hb : (β z).re * 2 = p' := by rw [hβre, hz0]; ring
    exact boundary z 2 2 Real.HolderConjugate.two_two (Or.inl rfl) hz0.ge (by linarith) ha hb
  have hline1 : ∀ z ∈ Complex.re ⁻¹' {1}, ‖Φ z‖ ≤ M := by
    intro z hz
    have hz1 : z.re = 1 := hz
    have ha : (α z).re * q = p := by
      rw [hαre, hz1, sub_self, zero_div, zero_add]
      field_simp
    have hb : (β z).re * q' = p' := by
      rw [hβre, hz1, sub_self, zero_div, zero_add, one_mul, hq']
      have : q - 1 ≠ 0 := by linarith only [hq]
      field_simp
    exact boundary z q q' hqc (Or.inr rfl) (by linarith) hz1.le ha hb
  -- three lines
  set θ : ℝ := (1 / 2 - 1 / p) / (1 / 2 - 1 / q) with hθ
  have hden : 0 < 1 / 2 - 1 / q := sub_pos.mpr (one_div_lt_one_div_of_lt two_pos hq)
  have hθ0 : 0 ≤ θ :=
    div_nonneg (sub_nonneg.mpr (one_div_le_one_div_of_le two_pos hp)) hden.le
  have hθ1 : θ ≤ 1 := by
    rw [hθ, div_le_one hden]
    have := one_div_le_one_div_of_le hp0 hpq
    linarith only [this]
  have hkey : (1 - θ) / 2 + θ / q = 1 / p := by
    have h : θ * (1 / 2 - 1 / q) = 1 / 2 - 1 / p := div_mul_cancel₀ _ hden.ne'
    have e : (1 - θ) / 2 + θ / q = 1 / 2 - θ * (1 / 2 - 1 / q) := by ring
    rw [e, h]
    ring
  have hα1 : α (θ : ℂ) = 1 := by
    have h : p * ((1 - θ) / 2 + θ / q) = 1 := by
      rw [hkey]
      field_simp
    have := congrArg (fun r : ℝ => (r : ℂ)) h
    push_cast at this
    exact this
  have hβ1 : β (θ : ℂ) = 1 := by
    have h : p' * ((1 - θ) / 2 + θ * (1 - q⁻¹)) = 1 := by
      have e : (1 - θ) / 2 + θ * (1 - q⁻¹) = 1 - ((1 - θ) / 2 + θ / q) := by ring
      rw [e, hkey, hp']
      have : p - 1 ≠ 0 := by linarith only [hp]
      field_simp
    have := congrArg (fun r : ℝ => (r : ℂ)) h
    push_cast at this
    exact this
  have h3 := Complex.HadamardThreeLines.norm_le_interp_of_mem_verticalClosedStrip₀₁' Φ
    (z := (θ : ℂ)) (a := M) (b := M)
    (show (θ : ℂ) ∈ Complex.HadamardThreeLines.verticalClosedStrip 0 1 from
      ⟨by simpa using hθ0, by simpa using hθ1⟩) hdc hbdd hline0 hline1

  rw [← Real.rpow_add hM0] at h3
  simp only [Complex.ofReal_re, sub_add_cancel, Real.rpow_one] at h3
  have hfin : Φ θ = ∫ x, T (hH.toLp _) x * K x ∂μ := by
    have e1 : (hHz (θ : ℂ) 2).toLp _ = hH.toLp _ := by
      refine MemLp.toLp_congr _ _ (Eventually.of_forall fun x => ?_)
      change rieszPow (α θ) (H x) = H x
      rw [hα1, rieszPow_one]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    have e2 : Kz (θ : ℂ) x = K x := by
      change rieszPow (β θ) (K x) = K x
      rw [hβ1, rieszPow_one]
    change T ((hHz (θ : ℂ) 2).toLp _) x * Kz (θ : ℂ) x = _
    rw [e1, e2]
  rwa [hfin] at h3

end SpontaneousStochasticity.Riesz
