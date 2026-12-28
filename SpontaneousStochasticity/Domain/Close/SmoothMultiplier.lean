module

public import Mathlib.Analysis.Distribution.Sobolev
import SpontaneousStochasticity.Domain.Close.FluxContinuity
import SpontaneousStochasticity.Domain.CubeSubcritical
import Mathlib.Analysis.Calculus.ContDiff.RCLike

/-! # Cutoff products in the positive Bessel norm -/

public section

namespace SpontaneousStochasticity.Domain

open Filter MeasureTheory TemperedDistribution
open scoped ENNReal SchwartzMap Topology

variable {d : ℕ}

/-- Smooth compact scalar cutoffs give bounded operators on the positive
Bessel norm. -/
theorem domain_smooth_bessel_multiplier {θ : ℝ} (hθ : 0 < θ) (hθ' : θ < 1)
    (b : (EuclideanSpace ℝ (Fin d)) → ℝ) (hb : ContDiff ℝ (⊤ : ℕ∞) b) (hbs : HasCompactSupport b) :
    ∃ T : (Lp (α := EuclideanSpace ℝ (Fin d)) ℂ 2 volume) →L[ℂ] (Lp (α := EuclideanSpace ℝ (Fin d)) ℂ 2 volume), ∀ (u v : (Lp (α := EuclideanSpace ℝ (Fin d)) ℂ 2 volume)), besselPotential _ ℂ θ (Lp.toTemperedDistributionCLM ℂ volume 2 u) = Lp.toTemperedDistributionCLM ℂ volume 2 v →
      ∃ w : (Lp (α := EuclideanSpace ℝ (Fin d)) ℂ 2 volume), (∀ᵐ x ∂volume, w x = b x • u x) ∧ besselPotential _ ℂ θ (Lp.toTemperedDistributionCLM ℂ volume 2 w) = Lp.toTemperedDistributionCLM ℂ volume 2 (T v) := by
  obtain ⟨L, hL⟩ := hb.lipschitzWith_of_hasCompactSupport hbs (by simp)
  obtain ⟨M, hM⟩ := hbs.exists_bound_of_continuous hb.continuous
  let C := max M (L : ℝ)
  refine domain_bessel_test_multiplier hθ hθ' le_rfl b C
    ((NNReal.coe_nonneg L).trans (le_max_right ..)) (fun x => (hM x).trans (le_max_left ..)) ?_
  intro x y
  rw [Real.rpow_one]
  exact ((hL.norm_sub_le y x)).trans (mul_le_mul_of_nonneg_right (le_max_right ..) (norm_nonneg _))

/-- Strong convergence of Bessel representatives at nonnegative order
implies strong convergence of their unweighted densities. -/
theorem domain_bessel_density_tendsto {θ : ℝ} (hθ : 0 ≤ θ)
    (u v : ℕ → (Lp (α := EuclideanSpace ℝ (Fin d)) ℂ 2 volume)) (u₀ v₀ : (Lp (α := EuclideanSpace ℝ (Fin d)) ℂ 2 volume)) (h : ∀ n, besselPotential _ ℂ θ (Lp.toTemperedDistributionCLM ℂ volume 2 (u n)) = Lp.toTemperedDistributionCLM ℂ volume 2 (v n))
    (h₀ : besselPotential _ ℂ θ (Lp.toTemperedDistributionCLM ℂ volume 2 u₀) = Lp.toTemperedDistributionCLM ℂ volume 2 v₀) (hv : Tendsto v atTop (𝓝 v₀)) :
    Tendsto u atTop (𝓝 u₀) := by
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have H := (hv.sub (tendsto_const_nhds (x := v₀))).norm
  rw [sub_self, norm_zero] at H
  refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) H
  have hs : besselPotential _ ℂ θ (Lp.toTemperedDistributionCLM ℂ volume 2 (u n - u₀)) = Lp.toTemperedDistributionCLM ℂ volume 2 (v n - v₀) := by rw [map_sub, map_sub, h, h₀, map_sub]
  obtain ⟨z, hz, hzn⟩ := domain_lower_bessel_gradient hθ hs
  have he : z = u n - u₀ := by
    apply (LinearMap.ker_eq_bot.mp Lp.ker_toTemperedDistributionCLM_eq_bot :
      Function.Injective ((Lp.toTemperedDistributionCLM ℂ (volume : Measure (EuclideanSpace ℝ (Fin d))) 2)).toLinearMap)
    rw [besselPotential_zero, ContinuousLinearMap.id_apply] at hz
    exact hz.symm
  exact he ▸ hzn

end SpontaneousStochasticity.Domain
