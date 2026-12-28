module

public import Mathlib.Analysis.Distribution.Sobolev
public import SpontaneousStochasticity.Endpoint.Mollifier
import SpontaneousStochasticity.Domain.Close.BesselMollification
import SpontaneousStochasticity.Endpoint.DerivativeDensity
import SpontaneousStochasticity.Endpoint.DyadicPieces
import SpontaneousStochasticity.Endpoint.FourierConvolution
import SpontaneousStochasticity.Endpoint.KernelScale

/-! # Mollification of a weak derivative in negative Sobolev norm -/

public section

namespace SpontaneousStochasticity.Domain

open Endpoint Filter FourierTransform LineDeriv MeasureTheory TemperedDistribution
open scoped ENNReal Convolution SchwartzMap Topology

variable {d : ℕ}

private theorem domain_symbol_temperate_growth (n : ℕ) :
    (dyadicMollifierSymbol (d := d) n).HasTemperateGrowth := by
  let φ : 𝓢(EuclideanSpace ℝ (Fin d), ℂ) := ((hasCompactSupport_dyadicMollifier n).comp_left Complex.ofReal_zero).toSchwartzMap
    (Complex.ofRealCLM.contDiff.comp (dyadicMollifier_contDiff n))
  have he : (𝓕 φ : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) = (dyadicMollifierSymbol n : (EuclideanSpace ℝ (Fin d)) → ℂ) := by
    rw [SchwartzMap.fourier_coe]
    rfl
  rw [← he]
  exact (𝓕 φ).hasTemperateGrowth

private theorem domain_mollifier_multiplier_lp (n : ℕ) (u v : (Lp (α := EuclideanSpace ℝ (Fin d)) ℂ 2 volume))
    (hv : (𝓕 v : (Lp (α := EuclideanSpace ℝ (Fin d)) ℂ 2 volume)) =ᵐ[volume] fun x : (EuclideanSpace ℝ (Fin d)) => dyadicMollifierSymbol n x * (𝓕 u) x) :
    fourierMultiplierCLM ℂ (dyadicMollifierSymbol n) (Lp.toTemperedDistributionCLM ℂ volume 2 u) = Lp.toTemperedDistributionCLM ℂ volume 2 v := by
  have hg := domain_symbol_temperate_growth (d := d) n
  apply (fourierEquiv ℂ 𝓢'(EuclideanSpace ℝ (Fin d), ℂ)).injective
  change 𝓕 (fourierMultiplierCLM ℂ (dyadicMollifierSymbol n) (Lp.toTemperedDistributionCLM ℂ volume 2 u)) = 𝓕 (Lp.toTemperedDistributionCLM ℂ volume 2 v)
  simp only [TemperedDistribution.fourierMultiplierCLM_apply, FourierTransform.fourier_fourierInv_eq,
    Lp.toTemperedDistributionCLM_apply, Lp.fourier_toTemperedDistribution_eq]
  ext φ
  rw [TemperedDistribution.smulLeftCLM_apply_apply, Lp.toTemperedDistribution_apply,
    Lp.toTemperedDistribution_apply]
  apply integral_congr_ae
  filter_upwards [hv] with x hx
  rw [hx, SchwartzMap.smulLeftCLM_apply_apply hg]
  simp only [smul_eq_mul]
  ring

private theorem domain_mollifier_multiplier_derivative (n : ℕ) (m : (EuclideanSpace ℝ (Fin d))) (u : 𝓢'(EuclideanSpace ℝ (Fin d), ℂ)) :
    lineDerivOp m (fourierMultiplierCLM ℂ (dyadicMollifierSymbol n) u) =
      fourierMultiplierCLM ℂ (dyadicMollifierSymbol n) (lineDerivOp m u) := by
  simp only [lineDeriv_eq_fourierMultiplierCLM, map_smul]
  congr 1
  rw [TemperedDistribution.fourierMultiplierCLM_fourierMultiplierCLM_apply
        (domain_symbol_temperate_growth n) (by fun_prop),
    TemperedDistribution.fourierMultiplierCLM_fourierMultiplierCLM_apply
        (by fun_prop) (domain_symbol_temperate_growth n), mul_comm]

private theorem domain_mollifier_multiplier_bessel (n : ℕ) (s : ℝ) (u : 𝓢'(EuclideanSpace ℝ (Fin d), ℂ)) :
    besselPotential _ ℂ s (fourierMultiplierCLM ℂ (dyadicMollifierSymbol n) u) =
      fourierMultiplierCLM ℂ (dyadicMollifierSymbol n) (besselPotential _ ℂ s u) := by
  unfold besselPotential
  rw [TemperedDistribution.fourierMultiplierCLM_fourierMultiplierCLM_apply
        (domain_symbol_temperate_growth n) (by fun_prop),
    TemperedDistribution.fourierMultiplierCLM_fourierMultiplierCLM_apply
        (by fun_prop) (domain_symbol_temperate_growth n), mul_comm]

/-- If a weak directional derivative has an L² Bessel representative,
the Bessel representatives of its mollifications converge strongly. -/
theorem domain_mollified_derivative_tendsto_bessel (s : ℝ) (m : (EuclideanSpace ℝ (Fin d))) (u v : (Lp (α := EuclideanSpace ℝ (Fin d)) ℂ 2 volume))
    (hv : besselPotential _ ℂ s (lineDerivOp m (Lp.toTemperedDistributionCLM ℂ volume 2 u)) = Lp.toTemperedDistributionCLM ℂ volume 2 v) :
    ∃ (G V : ℕ → (Lp (α := EuclideanSpace ℝ (Fin d)) ℂ 2 volume)),
      (∀ n, (G n : (EuclideanSpace ℝ (Fin d)) → ℂ) =ᵐ[volume] fun x => fderiv ℝ (dyadicSmooth n (u : (EuclideanSpace ℝ (Fin d)) → ℂ)) x m) ∧
      (∀ n, besselPotential _ ℂ s (Lp.toTemperedDistributionCLM ℂ volume 2 (G n)) = Lp.toTemperedDistributionCLM ℂ volume 2 (V n)) ∧ Tendsto V atTop (𝓝 v) := by
  choose S hS using fun n => (existsUnique_dyadicSmooth_fourier u n).exists
  choose V hV using fun n => (existsUnique_dyadicSmooth_fourier v n).exists
  have hex (n : ℕ) : ∃ g : (Lp (α := EuclideanSpace ℝ (Fin d)) ℂ 2 volume), (g : (EuclideanSpace ℝ (Fin d)) → ℂ) =ᵐ[volume]
      fun x => fderiv ℝ (dyadicSmooth n (u : (EuclideanSpace ℝ (Fin d)) → ℂ)) x m := by
    obtain ⟨g, hg, _⟩ := exists_convolutionLp_fourier_ae (dyadicMollifierDeriv_contDiff n m)
      (dyadicMollifierDeriv_hasCompactSupport n m) u
    refine ⟨g, hg.mono fun x hx => ?_⟩
    change g x = fderiv ℝ (dyadicSmooth n (u : (EuclideanSpace ℝ (Fin d)) → ℂ)) x m
    rw [hx, convolution_lsmul_swap,
      fderiv_dyadicSmooth_apply_of_locallyIntegrable n
        ((Lp.memLp u).locallyIntegrable (by norm_num)) x m]
    rfl
  choose G hG using hex
  refine ⟨G, V, hG, fun n => ?_, domain_mollify_tendsto_l2 v V (fun n => (hV n).2)⟩
  have hD : lineDerivOp m (Lp.toTemperedDistributionCLM ℂ volume 2 (S n)) = Lp.toTemperedDistributionCLM ℂ volume 2 (G n) :=
    lineDerivOp_toTemperedDistribution_eq_of_contDiff
      ((contDiff_dyadicSmooth_of_locallyIntegrable n
        ((Lp.memLp u).locallyIntegrable (by norm_num))).of_le (by simp))
      (hS n).1 m (hG n)
  rw [← hD, ← domain_mollifier_multiplier_lp n u (S n) (hS n).2,
    domain_mollifier_multiplier_derivative, domain_mollifier_multiplier_bessel, hv,
    domain_mollifier_multiplier_lp n v (V n) (hV n).2]

end SpontaneousStochasticity.Domain
