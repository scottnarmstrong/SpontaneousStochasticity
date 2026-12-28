module

public import SpontaneousStochasticity.Fractional.Radial
public import SpontaneousStochasticity.Fractional.BesselNorm
import SpontaneousStochasticity.Fractional.Translation

/-! # The whole-space Gagliardo integral by Plancherel and Tonelli -/

public section

namespace SpontaneousStochasticity.Fractional

open MeasureTheory FourierTransform
open scoped ENNReal

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E]

/-- The squared Gagliardo seminorm with Euclidean distance and unnormalized
Lebesgue measure, or its restriction to a cell. It may be infinite. -/
@[expose] noncomputable def fractionalEnergy {F : Type*} [NormedAddCommGroup F]
    (s : ℝ) (μ : Measure E) (f : E → F) : ℝ≥0∞ :=
  ∫⁻ x, ∫⁻ y, ‖f y - f x‖ₑ ^ (2 : ℕ) *
    ENNReal.ofReal ((‖y - x‖ ^ ((Module.finrank ℝ E : ℝ) + 2 * s))⁻¹) ∂μ ∂μ

variable [FiniteDimensional ℝ E] [BorelSpace E]

local notation "L²" => Lp (α := E) ℂ 2 volume

private theorem lintegral_fourier_difference (h : E) (u : L²) :
    (∫⁻ x : E, ‖u (x + h) - u x‖ₑ ^ (2 : ℕ) ∂volume) =
    ∫⁻ ξ : E, ‖translationPhase h ξ - 1‖ₑ ^ (2 : ℕ) * ‖(𝓕 u) ξ‖ₑ ^ (2 : ℕ) ∂volume := by
  let T : L² →+ L² := Lp.compMeasurePreserving (fun x => x + h) (measurePreserving_add_right volume h)
  let v : L² := T u - u
  have hv : (v : E → ℂ) =ᵐ[volume] fun x => u (x + h) - u x := by
    filter_upwards [Lp.coeFn_sub (T u) u, Lp.coeFn_compMeasurePreserving u
      (measurePreserving_add_right volume h)] with x hx hx'
    exact hx.trans (congrArg (fun z : ℂ => z - u x) hx')
  have hf : ((𝓕 v : L²) : E → ℂ) =ᵐ[volume]
      fun ξ => (translationPhase h ξ - 1) * (𝓕 u) ξ := by
    have hsub : 𝓕 v = (𝓕 (T u) - 𝓕 u : L²) :=
      (Lp.fourierTransformₗᵢ E ℂ).map_sub (T u) u
    rw [hsub]
    filter_upwards [Lp.coeFn_sub (𝓕 (T u)) (𝓕 u), fourier_translate_ae h u] with ξ h₁ h₂
    exact h₁.trans (by change (𝓕 (T u) : L²) ξ - (𝓕 u) ξ = _
                       rw [h₂, sub_mul, one_mul])
  calc
    _ = ∫⁻ x : E, ‖v x‖ₑ ^ (2 : ℕ) ∂volume :=
      lintegral_congr_ae (hv.mono fun _ hx => congrArg (fun z : ℂ => ‖z‖ₑ ^ (2 : ℕ)) hx.symm)
    _ = ∫⁻ ξ : E, ‖(𝓕 v) ξ‖ₑ ^ (2 : ℕ) ∂volume := by
      rw [lintegral_enorm_sq_eq_eLpNorm_sq volume v (Lp.aestronglyMeasurable _),
        lintegral_enorm_sq_eq_eLpNorm_sq volume (𝓕 v : L²) (Lp.aestronglyMeasurable _),
        ← Lp.enorm_def, ← Lp.enorm_def, ← enorm_norm (𝓕 v), ← enorm_norm v, Lp.norm_fourier_eq]
    _ = _ := lintegral_congr_ae (hf.mono fun ξ hx => by
      change ‖(𝓕 v) ξ‖ₑ ^ (2 : ℕ) = _
      rw [hx, enorm_mul, mul_pow])

private theorem fractionalEnergy_eq_lintegral_translate (s : ℝ) (u : L²) :
    fractionalEnergy s volume (u : E → ℂ) =
      ∫⁻ h : E, (∫⁻ x : E, ‖u (x + h) - u x‖ₑ ^ (2 : ℕ) ∂volume) *
        ENNReal.ofReal ((‖h‖ ^ ((Module.finrank ℝ E : ℝ) + 2 * s))⁻¹) ∂volume := by
  let k : E → ℝ≥0∞ := fun h =>
    ENNReal.ofReal ((‖h‖ ^ ((Module.finrank ℝ E : ℝ) + 2 * s))⁻¹)
  have hk : Measurable k := by unfold k; fun_prop
  have hu : Measurable (u : E → ℂ) := (Lp.stronglyMeasurable u).measurable
  let F : E → E → ℝ≥0∞ := fun x h => ‖u (x + h) - u x‖ₑ ^ (2 : ℕ) * k h
  have hF : Measurable (Function.uncurry F) := by
    change Measurable (fun z : E × E => ‖u (z.1 + z.2) - u z.1‖ₑ ^ (2 : ℕ) * k z.2)
    fun_prop
  calc
    _ = ∫⁻ x : E, ∫⁻ h : E, F x h ∂volume ∂volume := by
      apply lintegral_congr
      intro x
      let g : E → ℝ≥0∞ := fun y => ‖u y - u x‖ₑ ^ (2 : ℕ) * k (y - x)
      have hg : Measurable g := by unfold g; fun_prop
      rw [← (measurePreserving_add_left volume x).lintegral_comp hg]
      exact lintegral_congr fun h => by simp only [g, F, add_sub_cancel_left]
    _ = ∫⁻ h : E, ∫⁻ x : E, F x h ∂volume ∂volume := lintegral_lintegral_swap hF.aemeasurable
    _ = _ := lintegral_congr fun h => lintegral_mul_const _ (by fun_prop)

/-- Plancherel on translates followed by Tonelli gives the exact extended
Gagliardo energy formula with the radial Fourier weight. -/
theorem exists_fractionalEnergy_eq_fourier [SecondCountableTopology E] {s : ℝ} (hs : 0 < s) (hs' : s < 1) :
    ∃ c : ℝ≥0∞, 0 < c ∧ c < ⊤ ∧ ∀ u : L²,
      fractionalEnergy s volume (u : E → ℂ) =
        c * ∫⁻ ξ : E, ENNReal.ofReal (‖ξ‖ ^ (2 * s)) * ‖(𝓕 u) ξ‖ₑ ^ (2 : ℕ) ∂volume := by
  obtain ⟨c, hc, hct, hradial⟩ := exists_fractional_fourier_weight (E := E) hs hs'
  refine ⟨c, hc, hct, fun u => ?_⟩
  let w : E → ℝ≥0∞ := fun ξ => ‖(𝓕 u) ξ‖ₑ ^ (2 : ℕ)
  let G : E → E → ℝ≥0∞ := fun h ξ => fractionalFourierKernel s ξ h * w ξ
  have hw : Measurable w := (Lp.stronglyMeasurable (𝓕 u)).measurable.enorm.pow_const _
  have hG : Measurable (Function.uncurry G) :=
    ((measurable_fractionalFourierKernel (E := E) s).comp measurable_swap).mul
      (hw.comp measurable_snd)
  calc
    _ = ∫⁻ h : E, ∫⁻ ξ : E, G h ξ ∂volume ∂volume := by
      rw [fractionalEnergy_eq_lintegral_translate]
      apply lintegral_congr
      intro h
      rw [lintegral_fourier_difference, ← lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]
      apply lintegral_congr
      intro ξ
      simp only [G, w, fractionalFourierKernel, translationPhase, real_inner_comm h ξ]
      rw [div_eq_mul_inv, ENNReal.ofReal_mul (sq_nonneg _), ENNReal.ofReal_pow (norm_nonneg _),
        ofReal_norm, mul_right_comm]
    _ = ∫⁻ ξ : E, ∫⁻ h : E, G h ξ ∂volume ∂volume := lintegral_lintegral_swap hG.aemeasurable
    _ = _ := by
      rw [← lintegral_const_mul' _ _ hct.ne]
      apply lintegral_congr
      intro ξ
      change ∫⁻ h : E, fractionalFourierKernel s ξ h * w ξ ∂volume = _
      rw [lintegral_mul_const _ (measurable_fractionalFourierKernel_right s ξ), hradial, mul_assoc]

end SpontaneousStochasticity.Fractional
