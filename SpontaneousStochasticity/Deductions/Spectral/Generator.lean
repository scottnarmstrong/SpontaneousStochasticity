module

public import SpontaneousStochasticity.TranslationSpectral.SpectralCalculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Function.LpSpace.Complete

/-! # The translation generator from square-integrable character quotients -/

public section

namespace SpontaneousStochasticity.Deductions.Spectral

open MeasureTheory BoundedContinuousFunction Set Filter TranslationSpectral
open scoped ENNReal Topology RealInnerProductSpace

private theorem lintegral_sq_enorm {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (v : α → ℂ) (hv : AEStronglyMeasurable v μ) :
    (∫⁻ ξ, ‖v ξ‖ₑ ^ (2 : ℕ) ∂μ) = (eLpNorm v 2 μ) ^ (2 : ℕ) := by
  rw [eLpNorm_eq_eLpNorm' (by norm_num : (2 : ℝ≥0∞) ≠ 0) (by simp) hv]
  simp only [ENNReal.toReal_ofNat, eLpNorm'_eq_lintegral_enorm, ENNReal.rpow_two]
  rw [← ENNReal.rpow_two, ← ENNReal.rpow_mul]
  norm_num

private theorem continuous_sq_enorm {F : Type*} [SeminormedAddGroup F] :
    Continuous (fun z : F => ‖z‖ₑ ^ (2 : ℕ)) := by
  simpa only [Function.comp_def, ENNReal.rpow_two] using
    (ENNReal.continuous_rpow_const (y := 2)).comp (continuous_enorm (E := F))

variable {E H : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private noncomputable def characterQuotient (e : E) (t : ℝ) (ξ : E) : ℂ :=
  t⁻¹ • (innerProbChar (t • e) ξ - 1)

private def generatorSymbol (e ξ : E) : ℂ := ↑⟪ξ, e⟫ * Complex.I

private theorem continuous_characterQuotient (e : E) (t : ℝ) :
    Continuous (characterQuotient e t) := by
  unfold characterQuotient
  exact ((innerProbChar (t • e)).continuous.sub continuous_const).const_smul t⁻¹

private theorem continuous_generatorSymbol (e : E) : Continuous (generatorSymbol e) := by
  unfold generatorSymbol
  fun_prop

private theorem tendsto_characterQuotient (e ξ : E) :
    Tendsto (fun t => characterQuotient e t ξ) (𝓝[≠] 0) (𝓝 (generatorSymbol e ξ)) := by
  let a := generatorSymbol e ξ
  have hd : HasDerivAt (fun t : ℝ => (t : ℂ) * a) a 0 := by
    simpa only [Complex.ofRealCLM_apply, Complex.ofReal_one, one_mul] using
      (Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).mul_const a
  have hd' : HasDerivAt (fun t : ℝ => Complex.exp ((t : ℂ) * a)) a 0 := by
    simpa only [Complex.ofReal_zero, zero_mul, Complex.exp_zero, one_mul] using hd.cexp
  convert hd'.tendsto_slope_zero using 2 with t
  simp only [characterQuotient, zero_add, Complex.ofReal_zero, zero_mul, Complex.exp_zero,
    innerProbChar_apply, real_inner_smul_right, Complex.ofReal_mul, a, generatorSymbol, mul_assoc]

private theorem norm_characterQuotient_le (e ξ : E) (t : ℝ) :
    ‖characterQuotient e t ξ‖ ≤ ‖generatorSymbol e ξ‖ := by
  by_cases ht : t = 0
  · simp [ht, characterQuotient]
  simp only [characterQuotient, generatorSymbol, norm_smul, innerProbChar_apply,
    real_inner_smul_right, norm_mul, Complex.norm_real, Complex.norm_I, mul_one]
  rw [mul_comm (↑(t * ⟪ξ, e⟫) : ℂ) Complex.I]
  calc
    _ ≤ ‖t⁻¹‖ * ‖t * ⟪ξ, e⟫‖ :=
      mul_le_mul_of_nonneg_left Real.norm_exp_I_mul_ofReal_sub_one_le (norm_nonneg _)
    _ = ‖⟪ξ, e⟫‖ := by
      rw [norm_mul, ← mul_assoc, ← norm_mul, inv_mul_cancel₀ ht, norm_one, one_mul]

variable [MeasurableSpace E] [BorelSpace E]

private theorem ae_characterQuotient (μ : Measure E) [IsFiniteMeasure μ] (e : E) (t : ℝ) :
    (↑(t⁻¹ • (shellCharacterLp μ (t • e) - shellCharacterLp μ 0)) : E → ℂ) =ᵐ[μ]
      characterQuotient e t := by
  filter_upwards [Lp.coeFn_smul t⁻¹ (shellCharacterLp μ (t • e) - shellCharacterLp μ 0),
    Lp.coeFn_sub (shellCharacterLp μ (t • e)) (shellCharacterLp μ 0),
    ae_shellCharacterLp μ (t • e), ae_shellCharacterLp μ 0] with ξ h₁ h₂ h₃ h₄
  rw [h₁, Pi.smul_apply, h₂, Pi.sub_apply, h₃, h₄, innerProbChar_zero]
  rfl

private theorem memLp_generatorSymbol (μ : Measure E) (e : E) (a : ℕ → ℝ)
    (ha : Tendsto a atTop (𝓝[≠] 0)) (B : ℝ≥0∞) (hB : B ≠ ∞)
    (hquot : Tendsto (fun n => (eLpNorm (characterQuotient e (a n)) 2 μ) ^ (2 : ℕ))
      atTop (𝓝 B)) :
    MemLp (generatorSymbol e) 2 μ := by
  have hpt (ξ : E) : Tendsto (fun n => ‖characterQuotient e (a n) ξ‖ₑ ^ (2 : ℕ))
      atTop (𝓝 (‖generatorSymbol e ξ‖ₑ ^ (2 : ℕ))) :=
    continuous_sq_enorm.continuousAt.tendsto.comp ((tendsto_characterQuotient e ξ).comp ha)
  have hfatou : (∫⁻ ξ, ‖generatorSymbol e ξ‖ₑ ^ (2 : ℕ) ∂μ) ≤ B := calc
    _ = ∫⁻ ξ, liminf (fun n => ‖characterQuotient e (a n) ξ‖ₑ ^ (2 : ℕ)) atTop ∂μ :=
      lintegral_congr_ae (ae_of_all _ fun ξ => (hpt ξ).liminf_eq.symm)
    _ ≤ liminf (fun n => ∫⁻ ξ, ‖characterQuotient e (a n) ξ‖ₑ ^ (2 : ℕ) ∂μ) atTop :=
      lintegral_liminf_le (fun n => (continuous_sq_enorm.comp (continuous_characterQuotient e (a n))).measurable)
    _ = B := by
      simp_rw [lintegral_sq_enorm μ _ (continuous_characterQuotient e _).aestronglyMeasurable]
      exact hquot.liminf_eq
  have hm := (continuous_generatorSymbol e).aestronglyMeasurable (μ := μ)
  rw [memLp_iff]
  rw [lintegral_sq_enorm μ _ hm] at hfatou
  by_contra! h
  have htop : (∞ : ℝ≥0∞) ≤ B := by simpa [top_unique h, pow_two] using hfatou
  exact hB (top_unique htop)

private theorem tendsto_characterQuotient_Lp (μ : Measure E) [IsFiniteMeasure μ] (e : E)
    (hm : MemLp (generatorSymbol e) 2 μ) :
    Tendsto (fun t : ℝ => t⁻¹ • (shellCharacterLp μ (t • e) - shellCharacterLp μ 0))
      (𝓝[≠] 0) (𝓝 (hm.toLp _)) := by
  let Q (t : ℝ) : Lp ℂ 2 μ := t⁻¹ • (shellCharacterLp μ (t • e) - shellCharacterLp μ 0)
  rw [tendsto_iff_seq_tendsto]
  intro a ha
  have hbound : (∫⁻ ξ, (2 * ‖generatorSymbol e ξ‖ₑ) ^ (2 : ℕ) ∂μ) ≠ ∞ := by
    simp_rw [mul_pow]
    have hmeas : Measurable (fun ξ => ‖generatorSymbol e ξ‖ₑ ^ (2 : ℕ)) :=
      (continuous_sq_enorm.comp (continuous_generatorSymbol e)).measurable
    rw [lintegral_const_mul _ hmeas,
      lintegral_sq_enorm μ _ (continuous_generatorSymbol e).aestronglyMeasurable]
    exact ENNReal.mul_ne_top (by norm_num) (ENNReal.pow_ne_top hm.eLpNorm_ne_top)
  have hlim : Tendsto
      (fun n => ∫⁻ ξ, ‖characterQuotient e (a n) ξ - generatorSymbol e ξ‖ₑ ^ (2 : ℕ) ∂μ)
      atTop (𝓝 0) := by
    have hl := tendsto_lintegral_of_dominated_convergence (μ := μ)
      (F := fun n ξ => ‖characterQuotient e (a n) ξ - generatorSymbol e ξ‖ₑ ^ (2 : ℕ))
      (f := fun _ => 0) (fun ξ => (2 * ‖generatorSymbol e ξ‖ₑ) ^ (2 : ℕ))
      (fun n => (continuous_sq_enorm.comp ((continuous_characterQuotient e (a n)).sub
        (continuous_generatorSymbol e))).measurable) ?_ hbound ?_
    · simpa only [lintegral_zero] using hl
    · intro n
      refine ae_of_all _ fun ξ => pow_le_pow_left' ?_ _
      rw [two_mul]
      exact enorm_sub_le.trans
        (add_le_add_left (enorm_le_iff_norm_le.mpr (norm_characterQuotient_le e ξ (a n))) _)
    · refine ae_of_all _ fun ξ => ?_
      have h := continuous_sq_enorm.continuousAt.tendsto.comp
        (((tendsto_characterQuotient e ξ).comp ha).sub_const (generatorSymbol e ξ))
      simpa only [Function.comp_def, sub_self, enorm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0)] using h
  apply (Lp.tendsto_Lp_iff_tendsto_eLpNorm' (fun n => Q (a n)) (hm.toLp _)).2
  have he (n : ℕ) :
      eLpNorm (⇑(Q (a n)) - ⇑(hm.toLp _)) 2 μ =
        (∫⁻ ξ, ‖characterQuotient e (a n) ξ - generatorSymbol e ξ‖ₑ ^ (2 : ℕ) ∂μ) ^
          (1 / 2 : ℝ) := by
    have hmeas := (Lp.aestronglyMeasurable (Q (a n))).sub (Lp.aestronglyMeasurable (hm.toLp _))
    rw [eLpNorm_eq_eLpNorm' (by norm_num : (2 : ℝ≥0∞) ≠ 0) (by simp) hmeas,
      ENNReal.toReal_ofNat, eLpNorm'_eq_lintegral_enorm]
    simp only [ENNReal.rpow_two]
    congr 1
    apply lintegral_congr_ae
    filter_upwards [ae_characterQuotient μ e (a n), hm.coeFn_toLp] with ξ h₂ h₃
    change Q (a n) ξ = _ at h₂
    simp only [Pi.sub_apply, h₂, h₃]
  simpa only [Function.comp_def, he, ENNReal.zero_rpow_of_pos (by norm_num : (0 : ℝ) < 1 / 2)] using
    (ENNReal.continuous_rpow_const (y := 1 / 2)).continuousAt.tendsto.comp hlim

variable [FiniteDimensional ℝ E]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Lemma 3.3(iii). A convergent directional difference quotient equals the
spectral multiplier with symbol `i ⟨ξ, e⟩`. -/
theorem unitarySpectralApply_generator (U : E → H ≃ₗᵢ[ℂ] H)
    (hzero : ∀ v, U 0 v = v) (hadd : ∀ x y v, U (x + y) v = U x (U y v))
    (hcont : ∀ f, Continuous fun x => U x f) (f g : H) (e : E)
    (hg : Tendsto (fun t : ℝ => t⁻¹ • (U (t • e) f - f)) (𝓝[≠] 0) (𝓝 g)) :
    ∃ hm : MemLp (fun ξ => ↑⟪ξ, e⟫ * Complex.I) 2
        (unitaryCoefficientMeasure U hzero hadd f (hcont f) : Measure E),
      g = unitarySpectralApply U hzero hadd hcont f _ hm := by
  let μ : Measure E := unitaryCoefficientMeasure U hzero hadd f (hcont f)
  let J := unitaryCyclicIsometry U hzero hadd f (hcont f)
  let Q (t : ℝ) : Lp ℂ 2 μ := t⁻¹ • (shellCharacterLp μ (t • e) - shellCharacterLp μ 0)
  have hJ (x : E) : J (shellCharacterLp μ x) = U x f :=
    unitaryCyclicIsometry_character U hzero hadd f (hcont f) x
  have hQ (t : ℝ) : J (Q t) = t⁻¹ • (U (t • e) f - f) := by
    change J (t⁻¹ • (shellCharacterLp μ (t • e) - shellCharacterLp μ 0)) = _
    rw [RCLike.real_smul_eq_coe_smul (K := ℂ) _ (_ - _), map_smul, map_sub, hJ, hJ,
      hzero, ← RCLike.real_smul_eq_coe_smul (K := ℂ)]
  have hQlim : Tendsto (fun t => J (Q t)) (𝓝[≠] 0) (𝓝 g) := hg.congr fun t => (hQ t).symm
  let a (n : ℕ) : ℝ := ((n : ℝ) + 1)⁻¹
  have ha : Tendsto a atTop (𝓝[≠] 0) := by
    refine tendsto_inf.2 ⟨tendsto_inv_atTop_zero.comp
      (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop),
      tendsto_principal.mpr (.of_forall fun n => ?_)⟩
    exact Set.mem_compl_singleton_iff.mpr (inv_ne_zero (by positivity : (n : ℝ) + 1 ≠ 0))
  have hnorm (t : ℝ) : eLpNorm (characterQuotient e t) 2 μ = ‖J (Q t)‖ₑ := by
    rw [J.enorm_map, Lp.enorm_def]
    exact (eLpNorm_congr_ae (ae_characterQuotient μ e t)).symm
  have hsq := (continuous_sq_enorm.continuousAt.tendsto.comp hQlim).comp ha
  simp only [Function.comp_def, ← hnorm] at hsq
  have hm := memLp_generatorSymbol μ e a ha (‖g‖ₑ ^ (2 : ℕ))
    (ENNReal.pow_ne_top enorm_ne_top) hsq
  refine ⟨hm, tendsto_nhds_unique hQlim ?_⟩
  exact (J.continuous.tendsto _).comp (tendsto_characterQuotient_Lp μ e hm)

end SpontaneousStochasticity.Deductions.Spectral
