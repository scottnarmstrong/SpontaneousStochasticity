module

public import SpontaneousStochasticity.Endpoint.KernelFourier
public import Mathlib.Analysis.Distribution.Sobolev
import SpontaneousStochasticity.Endpoint.SubcriticalConvergence
import SpontaneousStochasticity.Endpoint.DyadicPieces
import SpontaneousStochasticity.Fractional.BesselNorm

/-! # Mollification in Bessel coordinates -/

public section

namespace SpontaneousStochasticity.Domain

open Endpoint Filter MeasureTheory FourierTransform TemperedDistribution
open scoped ENNReal SchwartzMap Topology

variable {d : ℕ}

/-- Mollification commutes with the Bessel potential wherever both
representatives are given by L² densities. -/
private theorem domain_mollify_bessel_commute (s : ℝ) (u v : (Lp (α := (EuclideanSpace ℝ (Fin d))) ℂ 2 volume))
    (hv : besselPotential (EuclideanSpace ℝ (Fin d)) ℂ s (Lp.toTemperedDistribution u) = Lp.toTemperedDistribution v)
    (n : ℕ) (u' v' : (Lp (α := (EuclideanSpace ℝ (Fin d))) ℂ 2 volume))
    (hu' : (𝓕 u' : (Lp (α := (EuclideanSpace ℝ (Fin d))) ℂ 2 volume)) =ᵐ[volume] fun x : (EuclideanSpace ℝ (Fin d)) => dyadicMollifierSymbol n x * (𝓕 u) x)
    (hv' : (𝓕 v' : (Lp (α := (EuclideanSpace ℝ (Fin d))) ℂ 2 volume)) =ᵐ[volume] fun x : (EuclideanSpace ℝ (Fin d)) => dyadicMollifierSymbol n x * (𝓕 v) x) :
    besselPotential (EuclideanSpace ℝ (Fin d)) ℂ s (Lp.toTemperedDistribution u') = Lp.toTemperedDistribution v' := by
  apply (Fractional.besselPotential_eq_lp_iff_ae_fourier s u' v').mpr
  filter_upwards [hu', hv', (Fractional.besselPotential_eq_lp_iff_ae_fourier s u v).mp hv]
    with x hux hvx hx
  rw [hux, hvx, hx, mul_left_comm]

private theorem domain_mollifier_symbol_continuous (n : ℕ) : Continuous (dyadicMollifierSymbol (d := d) n) :=
  VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar (innerSL ℝ).continuous₂
    (((dyadicMollifier_contDiff n).continuous.integrable_of_hasCompactSupport
      (μ := volume) (hasCompactSupport_dyadicMollifier n)).ofReal)

/-- The dyadic Fourier multipliers converge strongly on L², including
after reflecting the frequency in the symbol. -/
theorem domain_dyadic_symbol_tendsto_l2 (f : (EuclideanSpace ℝ (Fin d)) → (EuclideanSpace ℝ (Fin d))) (hf : Measurable f)
    (v : (Lp (α := (EuclideanSpace ℝ (Fin d))) ℂ 2 volume)) (V : ℕ → (Lp (α := (EuclideanSpace ℝ (Fin d))) ℂ 2 volume))
    (hV : ∀ n, (𝓕 (V n) : (Lp (α := (EuclideanSpace ℝ (Fin d))) ℂ 2 volume)) =ᵐ[volume] fun x : (EuclideanSpace ℝ (Fin d)) =>
      dyadicMollifierSymbol n (f x) * (𝓕 v) x) : Tendsto V atTop (𝓝 v) := by
  let F := fun (n : ℕ) (x : (EuclideanSpace ℝ (Fin d))) => ‖dyadicMollifierSymbol n (f x) - 1‖ₑ ^ (2 : ℕ) * ‖(𝓕 v) x‖ₑ ^ (2 : ℕ)
  have hfourier (n : ℕ) : (𝓕 (V n - v) : (Lp (α := (EuclideanSpace ℝ (Fin d))) ℂ 2 volume)) =ᵐ[volume] fun x =>
      (dyadicMollifierSymbol n (f x) - 1) * (𝓕 v) x := by
    rw [show 𝓕 (V n - v) = (𝓕 (V n) - 𝓕 v : (Lp (α := (EuclideanSpace ℝ (Fin d))) ℂ 2 volume)) from
      (Lp.fourierTransformₗᵢ (EuclideanSpace ℝ (Fin d)) ℂ).map_sub _ _]
    filter_upwards [Lp.coeFn_sub (𝓕 (V n) : (Lp (α := (EuclideanSpace ℝ (Fin d))) ℂ 2 volume)) (𝓕 v), hV n] with x hx hVx
    rw [hx, Pi.sub_apply, hVx, sub_mul, one_mul]
  have hFn : Tendsto (fun n => ∫⁻ x : (EuclideanSpace ℝ (Fin d)), F n x ∂volume) atTop (𝓝 0) := by
    have H := tendsto_lintegral_of_dominated_convergence (μ := (volume : Measure (EuclideanSpace ℝ (Fin d))))
      (F := F) (f := fun _ => 0) (fun x => 4 * ‖(𝓕 v) x‖ₑ ^ (2 : ℕ))
    rw [lintegral_zero] at H
    apply H
    · intro n
      exact ((((domain_mollifier_symbol_continuous n).measurable.comp hf).sub measurable_const).enorm.pow_const _).fun_mul
        ((Lp.stronglyMeasurable _).measurable.enorm.pow_const _)
    · intro n
      filter_upwards with x
      have hh : ‖dyadicMollifierSymbol n (f x) - 1‖ ≤ 2 :=
        (norm_sub_le _ _).trans (by rw [norm_one]; linarith [norm_dyadicMollifierSymbol_le_one n (f x)])
      have hh' : ‖dyadicMollifierSymbol n (f x) - 1‖ₑ ≤ (2 : ℝ≥0∞) := by
        rw [← ofReal_norm, ← ENNReal.ofReal_ofNat]
        exact ENNReal.ofReal_le_ofReal hh
      unfold F
      exact mul_le_mul_left ((pow_le_pow_left' hh' 2).trans_eq (by norm_num)) _
    · rw [lintegral_const_mul' _ _ (by norm_num),
        Fractional.lintegral_enorm_sq_eq_eLpNorm_sq _ _ (Lp.aestronglyMeasurable _), ← Lp.enorm_def]
      finiteness
    · filter_upwards with x
      have h := (tendsto_dyadicMollifierSymbol (f x)).sub (tendsto_const_nhds (x := (1 : ℂ)))
      rw [sub_self] at h
      have hR : Tendsto (fun n => ‖dyadicMollifierSymbol n (f x) - 1‖ ^ (2 : ℕ)) atTop (𝓝 0) := by
        simpa only [norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0)] using h.norm.pow 2
      have hE := ENNReal.continuous_ofReal.continuousAt.tendsto.comp hR
      rw [ENNReal.ofReal_zero] at hE
      have hM := ENNReal.Tendsto.mul_const (b := ‖(𝓕 v) x‖ₑ ^ (2 : ℕ)) hE
        (Or.inr (by finiteness))
      simpa only [Function.comp_def, ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm,
        zero_mul] using hM
  have hE (n : ℕ) : (∫⁻ x : (EuclideanSpace ℝ (Fin d)), F n x ∂volume) = ‖V n - v‖ₑ ^ (2 : ℕ) := by
    have he : (∫⁻ x : (EuclideanSpace ℝ (Fin d)), ‖(𝓕 (V n - v)) x‖ₑ ^ (2 : ℕ) ∂volume) =
        ∫⁻ x : (EuclideanSpace ℝ (Fin d)), F n x ∂volume := by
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

/-- Every L² density converges under dyadic mollification in L². -/
theorem domain_mollify_tendsto_l2 (v : (Lp (α := (EuclideanSpace ℝ (Fin d))) ℂ 2 volume)) (V : ℕ → (Lp (α := (EuclideanSpace ℝ (Fin d))) ℂ 2 volume))
    (hV : ∀ n, (𝓕 (V n) : (Lp (α := (EuclideanSpace ℝ (Fin d))) ℂ 2 volume)) =ᵐ[volume] fun x : (EuclideanSpace ℝ (Fin d)) =>
      dyadicMollifierSymbol n x * (𝓕 v) x) : Tendsto V atTop (𝓝 v) :=
  domain_dyadic_symbol_tendsto_l2 id measurable_id v V hV

/-- Mollification converges in any Bessel norm in which the input has an
L² representative. -/
theorem domain_exists_mollify_tendsto_bessel (s : ℝ) (u v : (Lp (α := (EuclideanSpace ℝ (Fin d))) ℂ 2 volume))
    (hv : besselPotential (EuclideanSpace ℝ (Fin d)) ℂ s (Lp.toTemperedDistribution u) = Lp.toTemperedDistribution v) :
    ∃ (S V : ℕ → (Lp (α := (EuclideanSpace ℝ (Fin d))) ℂ 2 volume)), (∀ n, (S n : (EuclideanSpace ℝ (Fin d)) → ℂ) =ᵐ[volume] dyadicSmooth n u) ∧
      (∀ n, besselPotential (EuclideanSpace ℝ (Fin d)) ℂ s (Lp.toTemperedDistribution (S n)) =
        Lp.toTemperedDistribution (V n)) ∧ Tendsto V atTop (𝓝 v) := by
  choose S hS using fun n => (existsUnique_dyadicSmooth_fourier u n).exists
  choose V hV using fun n => (existsUnique_dyadicSmooth_fourier v n).exists
  exact ⟨S, V, fun n => (hS n).1, fun n =>
    domain_mollify_bessel_commute s u v hv n (S n) (V n) (hS n).2 (hV n).2,
    domain_mollify_tendsto_l2 v V (fun n => (hV n).2)⟩

end SpontaneousStochasticity.Domain
