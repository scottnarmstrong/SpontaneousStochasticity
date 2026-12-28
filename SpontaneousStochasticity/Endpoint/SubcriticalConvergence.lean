module

public import SpontaneousStochasticity.Endpoint.KernelFourier
public import SpontaneousStochasticity.Endpoint.Logarithmic
import SpontaneousStochasticity.Endpoint.DyadicPieces
import SpontaneousStochasticity.Fractional.BesselNorm
import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence

/-! # Strong convergence of dyadic smoothing below the critical exponent -/

public section

namespace SpontaneousStochasticity.Endpoint

open Function Filter MeasureTheory FourierTransform TemperedDistribution
open scoped ENNReal Convolution Topology

variable {d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)
local notation "L²" => Lp (α := E) ℂ 2 volume

private theorem symbol_continuous (n : ℕ) : Continuous (dyadicMollifierSymbol (d := d) n) :=
  VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar (innerSL ℝ).continuous₂
    (((dyadicMollifier_contDiff n).continuous.integrable_of_hasCompactSupport
      (μ := volume) (hasCompactSupport_dyadicMollifier n)).ofReal)

theorem tendsto_dyadicMollifierSymbol (ξ : E) :
    Tendsto (fun n : ℕ => dyadicMollifierSymbol n ξ) atTop (𝓝 1) := by
  have ht : Tendsto (fun n : ℕ => (2 : ℝ)⁻¹ ^ n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hsc : (fun n : ℕ => dyadicMollifierSymbol n ξ) =
      fun n => dyadicMollifierSymbol 0 (((2 : ℝ)⁻¹ ^ n) • ξ) :=
    funext fun n => dyadicMollifierSymbol_scale n ξ
  rw [hsc]
  simpa only [Function.comp_def, zero_smul, dyadicMollifierSymbol_zero_frequency] using
    ((symbol_continuous (d := d) 0).continuousAt.tendsto.comp (ht.smul tendsto_const_nhds) :
      Tendsto (fun n : ℕ => dyadicMollifierSymbol 0 (((2 : ℝ)⁻¹ ^ n) • ξ))
        atTop (𝓝 (dyadicMollifierSymbol 0 ((0 : ℝ) • ξ))))

private theorem existsUnique_bessel_rep_of_spectral {s : ℝ} {w : L²}
    (hw : (∫⁻ x : E, ENNReal.ofReal ((1 + ‖x‖ ^ (2 : ℕ)) ^ s) *
      ‖(𝓕 w) x‖ₑ ^ (2 : ℕ) ∂volume) < ⊤) :
    ∃! v : L², besselPotential E ℂ s (Lp.toTemperedDistribution w) = Lp.toTemperedDistribution v := by
  let I := ∫⁻ x : E, ENNReal.ofReal ((1 + ‖x‖ ^ (2 : ℕ)) ^ s) *
      ‖(𝓕 w) x‖ₑ ^ (2 : ℕ) ∂volume
  have h : I ≤ ENNReal.ofReal (Real.sqrt I.toReal) ^ (2 : ℕ) := by
    rw [← ENNReal.ofReal_pow (Real.sqrt_nonneg _), Real.sq_sqrt ENNReal.toReal_nonneg,
      ENNReal.ofReal_toReal hw.ne]
  obtain ⟨v, hv, _⟩ :=
    (Fractional.exists_besselPotential_eq_lp_norm_le_iff s w (Real.sqrt_nonneg _)).mpr h
  refine ⟨v, hv, fun z hz => ?_⟩
  have hinj : Injective (Lp.toTemperedDistributionCLM ℂ (volume : Measure E) 2) :=
    LinearMap.ker_eq_bot.mp Lp.ker_toTemperedDistributionCLM_eq_bot
  exact hinj (hz.symm.trans hv)

/-- The smoothed L² representatives converge in every Bessel order strictly
below the logarithmic endpoint. -/
theorem exists_dyadicSmooth_tendsto_bessel_of_lt {gamma s : ℝ} {u : L²}
    (hu : MemLogarithmicEndpoint gamma u) (hs : s < 1 - gamma / 2) :
    ∃ (S V : ℕ → L²) (v : L²),
      (∀ n, (S n : E → ℂ) =ᵐ[volume] dyadicSmooth n u) ∧
      besselPotential E ℂ s (Lp.toTemperedDistribution u) = Lp.toTemperedDistribution v ∧
      (∀ n, besselPotential E ℂ s (Lp.toTemperedDistribution (S n)) =
        Lp.toTemperedDistribution (V n)) ∧ Tendsto V atTop (𝓝 v) := by
  obtain ⟨v, hv⟩ := hu.exists_besselPotential_of_lt hs
  let S (n : ℕ) : L² := Classical.choose (existsUnique_dyadicSmooth_fourier u n)
  have hS (n : ℕ) :=
    (Classical.choose_spec (existsUnique_dyadicSmooth_fourier u n)).1
  let W := fun x : E => ENNReal.ofReal ((1 + ‖x‖ ^ (2 : ℕ)) ^ s) * ‖(𝓕 u) x‖ₑ ^ (2 : ℕ)
  have hW : (∫⁻ x : E, W x ∂volume) < ⊤ :=
    ((Fractional.exists_besselPotential_eq_lp_norm_le_iff s u (norm_nonneg v)).mp
      ⟨v, hv, le_rfl⟩).trans_lt (by finiteness)
  have hEx (n : ℕ) : ∃! z : L², besselPotential E ℂ s (Lp.toTemperedDistribution (S n)) =
      Lp.toTemperedDistribution z := by
    apply existsUnique_bessel_rep_of_spectral
    refine lt_of_le_of_lt (lintegral_mono_ae ?_) hW
    filter_upwards [(hS n).2] with x hx
    dsimp only [W]
    rw [hx, enorm_mul, mul_pow]
    have hn : ‖dyadicMollifierSymbol n x‖ₑ ≤ 1 := by
      rw [← ofReal_norm, ENNReal.ofReal_le_one]
      exact norm_dyadicMollifierSymbol_le_one n x
    gcongr
    simpa only [one_pow, one_mul] using mul_le_mul_left (pow_le_pow_left' hn 2) (‖(𝓕 u) x‖ₑ ^ (2 : ℕ))
  let V (n : ℕ) : L² := Classical.choose (hEx n)
  have hV (n : ℕ) := (Classical.choose_spec (hEx n)).1
  refine ⟨S, V, v, fun n => (hS n).1, hv, hV, ?_⟩
  let F := fun (n : ℕ) (x : E) => ‖dyadicMollifierSymbol n x - 1‖ₑ ^ (2 : ℕ) * ‖(𝓕 v) x‖ₑ ^ (2 : ℕ)
  have hfourier (n : ℕ) : (𝓕 (V n - v) : L²) =ᵐ[volume] fun x =>
      (dyadicMollifierSymbol n x - 1) * (𝓕 v) x := by
    rw [show 𝓕 (V n - v) = (𝓕 (V n) - 𝓕 v : L²) from
      (Lp.fourierTransformₗᵢ E ℂ).map_sub _ _]
    filter_upwards [Lp.coeFn_sub (𝓕 (V n) : L²) (𝓕 v),
      (Fractional.besselPotential_eq_lp_iff_ae_fourier s (S n) (V n)).mp (hV n),
      (Fractional.besselPotential_eq_lp_iff_ae_fourier s u v).mp hv, (hS n).2] with x h₁ h₂ h₃ h₄
    rw [h₁, Pi.sub_apply, h₂, h₃, h₄, sub_mul, one_mul]
    ring
  have hFn : Tendsto (fun n => ∫⁻ x : E, F n x ∂volume) atTop (𝓝 0) := by
    have H := tendsto_lintegral_of_dominated_convergence (μ := (volume : Measure E))
      (F := F) (f := fun _ => 0) (fun x => 4 * ‖(𝓕 v) x‖ₑ ^ (2 : ℕ))
    rw [lintegral_zero] at H
    apply H
    · intro n
      exact (((symbol_continuous n).sub continuous_const).measurable.enorm.pow_const _).fun_mul
        ((Lp.stronglyMeasurable _).measurable.enorm.pow_const _)
    · intro n
      filter_upwards with x
      have hh : ‖dyadicMollifierSymbol n x - 1‖ ≤ 2 :=
        (norm_sub_le _ _).trans (by rw [norm_one]; linarith [norm_dyadicMollifierSymbol_le_one n x])
      have hh' : ‖dyadicMollifierSymbol n x - 1‖ₑ ≤ (2 : ℝ≥0∞) := by
        rw [← ofReal_norm, ← ENNReal.ofReal_ofNat]
        exact ENNReal.ofReal_le_ofReal hh
      unfold F
      exact mul_le_mul_left ((pow_le_pow_left' hh' 2).trans_eq (by norm_num)) _
    · rw [lintegral_const_mul' _ _ (by norm_num),
        Fractional.lintegral_enorm_sq_eq_eLpNorm_sq _ _ (Lp.aestronglyMeasurable _), ← Lp.enorm_def]
      finiteness
    · filter_upwards with x
      have h := (tendsto_dyadicMollifierSymbol x).sub (tendsto_const_nhds (x := (1 : ℂ)))
      rw [sub_self] at h
      have hR : Tendsto (fun n => ‖dyadicMollifierSymbol n x - 1‖ ^ (2 : ℕ)) atTop (𝓝 0) := by
        simpa only [norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0)] using h.norm.pow 2
      have hE := ENNReal.continuous_ofReal.continuousAt.tendsto.comp hR
      rw [ENNReal.ofReal_zero] at hE
      have hM := ENNReal.Tendsto.mul_const (b := ‖(𝓕 v) x‖ₑ ^ (2 : ℕ)) hE
        (Or.inr (by finiteness))
      simpa only [Function.comp_def, ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm,
        zero_mul] using hM
  have hE (n : ℕ) : (∫⁻ x : E, F n x ∂volume) = ‖V n - v‖ₑ ^ (2 : ℕ) := by
    have he : (∫⁻ x : E, ‖(𝓕 (V n - v)) x‖ₑ ^ (2 : ℕ) ∂volume) =
        ∫⁻ x : E, F n x ∂volume := by
      apply lintegral_congr_ae
      filter_upwards [hfourier n] with x hx
      rw [hx, enorm_mul, mul_pow]
    rw [← he, Fractional.lintegral_enorm_sq_eq_eLpNorm_sq _ _ (Lp.aestronglyMeasurable _),
      ← Lp.enorm_def, ← enorm_norm (𝓕 (V n - v)), Lp.norm_fourier_eq, enorm_norm]
  simp_rw [hE] at hFn
  have hnorm : Tendsto (fun n => ‖V n - v‖ₑ) atTop (𝓝 0) := by
    have h := (ENNReal.continuous_rpow_const (y := 1 / 2)).continuousAt.tendsto.comp hFn
    simpa only [Function.comp_def, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul,
      show ((2 : ℕ) : ℝ) * (1 / 2) = 1 by norm_num, ENNReal.rpow_one,
      ENNReal.zero_rpow_of_pos (by norm_num : (0 : ℝ) < 1 / 2)] using h
  exact tendsto_iff_enorm_sub_tendsto_zero.mpr hnorm

end SpontaneousStochasticity.Endpoint
