module

public import SpontaneousStochasticity.Fractional.FrozenCarrier
import SpontaneousStochasticity.Fractional.BesselNorm

/-! # Real components of Schwartz tests in the Sobolev norm -/

public section

namespace SpontaneousStochasticity.Cellpair

open Homogenization MeasureTheory Fractional TemperedDistribution
open scoped ENNReal SchwartzMap

/-- A real linear contraction of a complex Schwartz function has a positive
Sobolev bound controlled by the complex Bessel norm. -/
theorem exists_cellpair_schwartz_parts_sobolev_le (d : ℕ) {θ : ℝ} (hθ : 0 < θ) (hθ' : θ < 1) :
    ∃ B ≥ 0, ∀ (φ : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) (L : ℂ →L[ℝ] ℝ),
      (∀ z, ‖L z‖ ≤ ‖z‖) →
      let f (x : Vec d) := L (φ (WithLp.toLp 2 x))
      let ψ := SchwartzMap.fourierMultiplierCLM ℂ
        (fun y : EuclideanSpace ℝ (Fin d) => Complex.ofReal ((1 + ‖y‖ ^ 2) ^ (θ / 2))) φ
      MemLp f 2 volume ∧ HasSobolevNormLE θ f (B * ‖ψ.toLp 2 volume‖) := by
  let X := EuclideanSpace ℝ (Fin d)
  obtain ⟨K, _, hKt, hcmp⟩ := exists_gagliardo_bessel_comparison (E := X) hθ hθ'
  obtain ⟨J, _, _, _, hback⟩ := exists_hasSobolevNormLE_fractional_comparison d hθ hθ'
  refine ⟨Real.sqrt J.toReal * Real.sqrt K.toReal, by positivity, ?_⟩
  intro φ L hL
  let g (y : X) := L (φ y)
  let f (x : Vec d) := g (WithLp.toLp 2 x)
  let w (y : X) := Complex.ofReal ((1 + ‖y‖ ^ 2) ^ (θ / 2))
  let ψ := SchwartzMap.fourierMultiplierCLM ℂ w φ
  let u := φ.toLp 2 volume
  let v := ψ.toLp 2 volume
  have hgu : MemLp g 2 volume := L.comp_memLp' (φ.memLp 2 volume)
  have hf : MemLp f 2 volume := hgu.comp_measurePreserving (PiLp.volume_preserving_toLp _)
  have hv : besselPotential X ℂ θ (Lp.toTemperedDistribution u) = Lp.toTemperedDistribution v := by
    have hw : w.HasTemperateGrowth := by unfold w; fun_prop
    change besselPotential X ℂ θ ((φ.toLp 2 volume : Lp ℂ 2 volume) : 𝓢'(X, ℂ)) =
      ((ψ.toLp 2 volume : Lp ℂ 2 volume) : 𝓢'(X, ℂ))
    rw [Lp.toTemperedDistribution_toLp_eq, Lp.toTemperedDistribution_toLp_eq]
    exact TemperedDistribution.fourierMultiplierCLM_toTemperedDistributionCLM_eq hw φ
  have hspec := (exists_besselPotential_eq_lp_norm_le_iff θ u (norm_nonneg v)).mp ⟨v, hv, le_rfl⟩
  have hd := (hcmp u).1.trans (mul_le_mul_right hspec K)
  have hcoe : (u : X → ℂ) =ᵐ[volume] φ := φ.coeFn_toLp 2 volume
  have hnorm : eLpNorm g 2 volume ≤ ‖u‖ₑ := by
    rw [Lp.enorm_def]
    apply eLpNorm_mono_ae hgu.aestronglyMeasurable
    filter_upwards [hcoe] with x hx
    rw [hx]
    exact hL (φ x)
  have henergy : fractionalEnergy θ volume g ≤ fractionalEnergy θ volume (u : X → ℂ) := by
    apply lintegral_mono_ae
    filter_upwards [hcoe] with x hx
    apply lintegral_mono_ae
    filter_upwards [hcoe] with y hy
    dsimp only [g]
    rw [hx, hy, ← map_sub]
    exact mul_le_mul_left (pow_le_pow_left' (enorm_le_iff_norm_le.mpr (hL (φ y - φ x))) 2) _
  have hfrac : fractionalNormSq θ f ≤ K * ENNReal.ofReal ‖v‖ ^ (2 : ℕ) := by
    change eLpNorm g 2 volume ^ (2 : ℕ) + fractionalEnergy θ volume g ≤ _
    exact (add_le_add (pow_le_pow_left' hnorm 2) henergy).trans hd
  have hK : K * ENNReal.ofReal ‖v‖ ^ (2 : ℕ) =
      ENNReal.ofReal (Real.sqrt K.toReal * ‖v‖) ^ (2 : ℕ) := by
    rw [ENNReal.ofReal_mul (Real.sqrt_nonneg _), mul_pow,
      ← ENNReal.ofReal_pow (Real.sqrt_nonneg _), Real.sq_sqrt ENNReal.toReal_nonneg,
      ENNReal.ofReal_toReal hKt.ne]
  rw [hK] at hfrac
  exact ⟨hf, by
    simpa only [mul_assoc] using hback f _ (by positivity) hf hfrac⟩

end SpontaneousStochasticity.Cellpair
