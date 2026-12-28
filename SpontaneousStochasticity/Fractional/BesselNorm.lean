module

public import Mathlib.Analysis.Distribution.Sobolev

/-! # The extended L² Fourier norm of the Bessel potential -/

public section

namespace SpontaneousStochasticity.Fractional

open MeasureTheory FourierTransform TemperedDistribution
open scoped ENNReal SchwartzMap

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

local notation "L²" => Lp (α := E) ℂ 2 volume

private noncomputable def besselWeight (s : ℝ) (x : E) : ℂ :=
  Complex.ofReal ((1 + ‖x‖ ^ 2) ^ (s / 2))

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem besselWeight_growth (s : ℝ) :
    (besselWeight (E := E) s).HasTemperateGrowth := by
  unfold besselWeight
  fun_prop

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem besselWeight_neg_mul (s : ℝ) (x : E) :
    besselWeight (-s) x * besselWeight s x = 1 := by
  simp only [besselWeight, ← Complex.ofReal_mul, ← Real.rpow_add (by positivity : 0 < 1 + ‖x‖ ^ 2)]
  rw [show -s / 2 + s / 2 = 0 by ring, Real.rpow_zero, Complex.ofReal_one]

private theorem memLp_besselWeight_of_nonpos {s : ℝ} (hs : s ≤ 0) :
    MemLp (besselWeight (E := E) s) ⊤ volume := by
  refine memLp_top_of_bound (besselWeight_growth s).1.continuous.aestronglyMeasurable 1 ?_
  filter_upwards with x
  rw [besselWeight, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  exact Real.rpow_le_one_of_one_le_of_nonpos (le_add_of_nonneg_right (sq_nonneg _)) (by linarith)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem smulLeftCLM_besselWeight_cancel (s : ℝ) (u : 𝓢'(E, ℂ)) :
    smulLeftCLM ℂ (besselWeight (-s)) (smulLeftCLM ℂ (besselWeight s) u) = u := by
  rw [smulLeftCLM_smulLeftCLM_apply (besselWeight_growth s) (besselWeight_growth (-s))]
  have h : besselWeight s * besselWeight (-s) = (fun _ : E => (1 : ℂ)) := by
    funext x
    exact (mul_comm _ _).trans (besselWeight_neg_mul s x)
  rw [h, smulLeftCLM_const, one_smul]

private theorem lp_toTemperedDistribution_injective :
    Function.Injective (Lp.toTemperedDistribution (E := E) (F := ℂ)
      (p := 2) (μ := volume)) :=
  (LinearMap.ker_eq_bot.mp Lp.ker_toTemperedDistributionCLM_eq_bot :
    Function.Injective (Lp.toTemperedDistributionCLM ℂ (volume : Measure E) 2).toLinearMap)

private theorem smulLeftCLM_besselWeight_eq_iff (s : ℝ) (u v : L²) :
    smulLeftCLM ℂ (besselWeight s) (u : 𝓢'(E, ℂ)) = v ↔
      (v : E → ℂ) =ᵐ[volume] fun x => besselWeight s x * u x := by
  by_cases hs : s ≤ 0
  · let hm := memLp_besselWeight_of_nonpos (E := E) hs
    let w : L² := hm.toLp _ • u
    have hwD : (w : 𝓢'(E, ℂ)) = smulLeftCLM ℂ (besselWeight s) (u : 𝓢'(E, ℂ)) :=
      Lp.toTemperedDistribution_smul_eq (besselWeight_growth s) hm u
    rw [← hwD]
    have hw : (w : E → ℂ) =ᵐ[volume] fun x => besselWeight s x * u x := by
      filter_upwards [Lp.coeFn_lpSMul (r := 2) (hm.toLp _) u, hm.coeFn_toLp] with x h₁ h₂
      rw [h₁]
      change (hm.toLp _) x * _ = _
      rw [h₂]
    exact ⟨fun h => (congrArg (fun z : L² => (z : E → ℂ))
        (lp_toTemperedDistribution_injective h)).symm ▸ hw,
      fun h => congrArg (fun z : L² => (z : 𝓢'(E, ℂ))) (Lp.ext (hw.trans h.symm))⟩
  · let hm := memLp_besselWeight_of_nonpos (E := E) (s := -s) (by linarith)
    let w : L² := hm.toLp _ • v
    have hw : (w : E → ℂ) =ᵐ[volume] fun x => besselWeight (-s) x * v x := by
      filter_upwards [Lp.coeFn_lpSMul (r := 2) (hm.toLp _) v, hm.coeFn_toLp] with x h₁ h₂
      rw [h₁]
      change (hm.toLp _) x * _ = _
      rw [h₂]
    have hdist : (w : 𝓢'(E, ℂ)) = smulLeftCLM ℂ (besselWeight (-s)) (v : 𝓢'(E, ℂ)) :=
      Lp.toTemperedDistribution_smul_eq (besselWeight_growth (-s)) hm v
    have hmul (x : E) : besselWeight s x * besselWeight (-s) x = 1 :=
      (mul_comm _ _).trans (besselWeight_neg_mul s x)
    constructor
    · intro h
      have hwu : w = u := lp_toTemperedDistribution_injective (by
        rw [hdist, ← h, smulLeftCLM_besselWeight_cancel])
      filter_upwards [hw] with x hx
      rw [hwu] at hx
      rw [hx, ← mul_assoc, hmul, one_mul]
    · intro h
      have hwu : w = u := by
        apply Lp.ext
        filter_upwards [hw, h] with x hx hv
        rw [hx, hv, ← mul_assoc, besselWeight_neg_mul, one_mul]
      rw [← hwu, hdist]
      simpa only [neg_neg] using smulLeftCLM_besselWeight_cancel (-s) (v : 𝓢'(E, ℂ))

/-- Fourier representatives of a Bessel potential are obtained by multiplying
the Fourier representative of its input by the Mathlib Bessel weight. -/
theorem besselPotential_eq_lp_iff_ae_fourier (s : ℝ) (u v : L²) :
    besselPotential E ℂ s (u : 𝓢'(E, ℂ)) = v ↔
      ((𝓕 v : L²) : E → ℂ) =ᵐ[volume] fun x => Complex.ofReal ((1 + ‖x‖ ^ 2) ^ (s / 2)) * (𝓕 u) x := by
  rw [← (fourierEquiv ℂ 𝓢'(E, ℂ)).injective.eq_iff]
  change 𝓕 (besselPotential E ℂ s (u : 𝓢'(E, ℂ))) = 𝓕 (v : 𝓢'(E, ℂ)) ↔ _
  rw [fourier_besselPotential_eq_smulLeftCLM_fourier_apply,
    Lp.fourier_toTemperedDistribution_eq, Lp.fourier_toTemperedDistribution_eq]
  exact smulLeftCLM_besselWeight_eq_iff s _ _

/-- The squared L² norm, as an extended nonnegative integral. -/
theorem lintegral_enorm_sq_eq_eLpNorm_sq {X F : Type*} [MeasurableSpace X]
    [NormedAddCommGroup F] (μ : Measure X) (f : X → F) (hf : AEStronglyMeasurable f μ) :
    (∫⁻ x, ‖f x‖ₑ ^ (2 : ℕ) ∂μ) = (eLpNorm f 2 μ) ^ (2 : ℕ) := by
  rw [eLpNorm_eq_eLpNorm' (by norm_num : (2 : ℝ≥0∞) ≠ 0) ENNReal.ofNat_ne_top hf]
  rw [ENNReal.toReal_ofNat]
  simpa only [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, ENNReal.rpow_natCast] using
    (lintegral_rpow_enorm_eq_rpow_eLpNorm' (μ := μ) (f := f) (by norm_num : (0 : ℝ) < 2))

/-- The squared norm bound on the Fourier side, allowing infinite values. -/
theorem exists_besselPotential_eq_lp_norm_le_iff (s : ℝ) (u : L²) {C : ℝ} (hC : 0 ≤ C) :
    (∃ v : L², besselPotential E ℂ s (u : 𝓢'(E, ℂ)) = v ∧ ‖v‖ ≤ C) ↔
      (∫⁻ x, ENNReal.ofReal ((1 + ‖x‖ ^ 2) ^ s) * ‖(𝓕 u) x‖ₑ ^ (2 : ℕ) ∂volume) ≤
        ENNReal.ofReal C ^ (2 : ℕ) := by
  let f : E → ℂ := fun x => besselWeight s x * (𝓕 u) x
  have hf : AEStronglyMeasurable f volume :=
    (besselWeight_growth s).1.continuous.aestronglyMeasurable.mul (Lp.aestronglyMeasurable _)
  have hpow (x : E) : ‖f x‖ₑ ^ (2 : ℕ) =
      ENNReal.ofReal ((1 + ‖x‖ ^ 2) ^ s) * ‖(𝓕 u) x‖ₑ ^ (2 : ℕ) := by
    rw [show f x = besselWeight s x * (𝓕 u) x from rfl, enorm_mul, mul_pow]
    congr 1
    rw [← ofReal_norm, besselWeight, Complex.norm_real, Real.norm_of_nonneg (by positivity),
      ← ENNReal.ofReal_pow (by positivity), ← Real.rpow_mul_natCast (by positivity)]
    norm_num
  have hnorm (v : L²) (hv : (v : E → ℂ) =ᵐ[volume] f) :
      eLpNorm f 2 volume = ENNReal.ofReal ‖v‖ := by
    rw [← eLpNorm_congr_ae hv, Lp.norm_def, ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top v)]
  rw [← lintegral_congr hpow, lintegral_enorm_sq_eq_eLpNorm_sq volume f hf, ← ENNReal.rpow_natCast,
    ← ENNReal.rpow_natCast, ENNReal.rpow_le_rpow_iff (by norm_num)]
  constructor
  · rintro ⟨v, hv, hvC⟩
    rw [hnorm (𝓕 v) ((besselPotential_eq_lp_iff_ae_fourier s u v).mp hv), Lp.norm_fourier_eq]
    exact ENNReal.ofReal_le_ofReal hvC
  · intro h
    have hm : MemLp f 2 volume := h.trans_lt ENNReal.ofReal_lt_top
    let w := hm.toLp f
    refine ⟨𝓕⁻ w, (besselPotential_eq_lp_iff_ae_fourier s u _).mpr ?_, ?_⟩
    · rw [fourier_fourierInv_eq]
      exact hm.coeFn_toLp
    · have hnorm' : ‖𝓕⁻ w‖ = ‖w‖ := (Lp.fourierTransformₗᵢ E ℂ).symm.norm_map w
      rw [hnorm w hm.coeFn_toLp] at h
      rw [hnorm']
      exact (ENNReal.ofReal_le_ofReal_iff hC).mp h

end SpontaneousStochasticity.Fractional
