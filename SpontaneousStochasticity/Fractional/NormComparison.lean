module

public import SpontaneousStochasticity.Fractional.Gagliardo
import Mathlib.Analysis.MeanInequalitiesPow

/-! # Inhomogeneous Fourier and Gagliardo norm comparison -/

public section

namespace SpontaneousStochasticity.Fractional

open MeasureTheory FourierTransform
open scoped ENNReal

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [SecondCountableTopology E]

local notation "L²" => Lp (α := E) ℂ 2 volume

private theorem bessel_weight_bounds {s r : ℝ} (hs : 0 ≤ s) (hs' : s ≤ 1) (hr : 0 ≤ r) :
    (1 : ℝ≥0∞) ≤ ENNReal.ofReal ((1 + r ^ 2) ^ s) ∧
    ENNReal.ofReal (r ^ (2 * s)) ≤ ENNReal.ofReal ((1 + r ^ 2) ^ s) ∧
    ENNReal.ofReal ((1 + r ^ 2) ^ s) ≤ 1 + ENNReal.ofReal (r ^ (2 * s)) := by
  have hp : (r ^ (2 : ℕ)) ^ s = r ^ (2 * s) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hr]
    norm_num
  have hr₂ : 0 ≤ r ^ (2 : ℕ) := sq_nonneg r
  constructor
  · rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (Real.one_le_rpow (le_add_of_nonneg_right hr₂) hs)
  constructor
  · rw [← hp]
    exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow hr₂ (le_add_of_nonneg_left zero_le_one) hs)
  · rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one (Real.rpow_nonneg hr _), ← hp]
    apply ENNReal.ofReal_le_ofReal
    simpa only [Real.one_rpow] using Real.rpow_add_le_add_rpow zero_le_one hr₂ hs hs'

omit [SecondCountableTopology E] in
private theorem spectral_sum_bounds (s : ℝ) (hs : 0 ≤ s) (hs' : s ≤ 1) (u : L²) :
    let w := fun x : E => ‖(𝓕 u) x‖ₑ ^ (2 : ℕ)
    let L := ∫⁻ x, w x ∂volume
    let H := ∫⁻ x, ENNReal.ofReal (‖x‖ ^ (2 * s)) * w x ∂volume
    let B := ∫⁻ x, ENNReal.ofReal ((1 + ‖x‖ ^ 2) ^ s) * w x ∂volume
    B ≤ L + H ∧ L + H ≤ 2 * B := by
  let w : E → ℝ≥0∞ := fun x => ‖(𝓕 u) x‖ₑ ^ (2 : ℕ)
  let p : E → ℝ≥0∞ := fun x => ENNReal.ofReal (‖x‖ ^ (2 * s))
  let q : E → ℝ≥0∞ := fun x => ENNReal.ofReal ((1 + ‖x‖ ^ 2) ^ s)
  let B : ℝ≥0∞ := ∫⁻ x, q x * w x ∂volume
  have hw : Measurable w := (Lp.stronglyMeasurable (𝓕 u)).measurable.enorm.pow_const _
  change B ≤ (∫⁻ x, w x ∂volume) + (∫⁻ x, p x * w x ∂volume) ∧
    (∫⁻ x, w x ∂volume) + (∫⁻ x, p x * w x ∂volume) ≤ 2 * B
  constructor
  · rw [← lintegral_add_left (μ := volume) hw (fun x => p x * w x)]
    apply lintegral_mono
    intro x
    calc
      q x * w x ≤ (1 + p x) * w x :=
        mul_le_mul_left (bessel_weight_bounds hs hs' (norm_nonneg x)).2.2 _
      _ = w x + p x * w x := by rw [add_mul, one_mul]
  · rw [two_mul B]
    apply add_le_add
    · exact lintegral_mono fun x => by
        simpa only [one_mul] using mul_le_mul_left
          (bessel_weight_bounds hs hs' (norm_nonneg x)).1 (w x)
    · exact lintegral_mono fun x => mul_le_mul_left
        (bessel_weight_bounds hs hs' (norm_nonneg x)).2.1 _

/-- Two-sided comparison of the squared inhomogeneous norms on L²,
expressed in extended nonnegative reals. -/
theorem exists_gagliardo_bessel_comparison {s : ℝ} (hs : 0 < s) (hs' : s < 1) :
    ∃ K : ℝ≥0∞, 0 < K ∧ K < ⊤ ∧ ∀ u : L²,
      let D := ‖u‖ₑ ^ (2 : ℕ) + fractionalEnergy s volume (u : E → ℂ)
      let B := ∫⁻ x, ENNReal.ofReal ((1 + ‖x‖ ^ 2) ^ s) * ‖(𝓕 u) x‖ₑ ^ (2 : ℕ) ∂volume
      D ≤ K * B ∧ B ≤ K * D := by
  obtain ⟨c, hc, hct, hradial⟩ := exists_fractionalEnergy_eq_fourier (E := E) hs hs'
  let a := max 1 c
  let b := max 1 c⁻¹
  let K := max (2 * a) b
  have ha : a < ⊤ := max_lt (by simp) hct
  have hb : b < ⊤ := max_lt (by simp) (ENNReal.inv_lt_top.mpr hc)
  have hk : K < ⊤ := max_lt (ENNReal.mul_lt_top ENNReal.ofNat_lt_top ha) hb
  refine ⟨K, (zero_lt_one.trans_le (le_max_left 1 c⁻¹)).trans_le (le_max_right _ _), hk, fun u => ?_⟩
  let L : ℝ≥0∞ := ∫⁻ x : E, ‖(𝓕 u) x‖ₑ ^ (2 : ℕ) ∂volume
  let H : ℝ≥0∞ := ∫⁻ x : E, ENNReal.ofReal (‖x‖ ^ (2 * s)) * ‖(𝓕 u) x‖ₑ ^ (2 : ℕ) ∂volume
  let B : ℝ≥0∞ := ∫⁻ x : E, ENNReal.ofReal ((1 + ‖x‖ ^ 2) ^ s) * ‖(𝓕 u) x‖ₑ ^ (2 : ℕ) ∂volume
  have hL : L = ‖u‖ₑ ^ (2 : ℕ) := by
    dsimp only [L]
    rw [lintegral_enorm_sq_eq_eLpNorm_sq _ _ (Lp.aestronglyMeasurable (𝓕 u)),
      ← Lp.enorm_def, ← enorm_norm (𝓕 u), Lp.norm_fourier_eq, enorm_norm]
  have hD : ‖u‖ₑ ^ (2 : ℕ) + fractionalEnergy s volume (u : E → ℂ) = L + c * H := by
    rw [← hL, hradial u]
  have hB : B ≤ L + H ∧ L + H ≤ 2 * B := spectral_sum_bounds s hs.le hs'.le u
  change _ ≤ K * B ∧ B ≤ K * _
  rw [hD]
  constructor
  · calc
      L + c * H ≤ a * L + a * H := add_le_add
        (by simpa only [one_mul] using mul_le_mul_left (le_max_left 1 c) L)
        (mul_le_mul_left (le_max_right 1 c) H)
      _ = a * (L + H) := (mul_add _ _ _).symm
      _ ≤ a * (2 * B) := mul_le_mul_right hB.2 _
      _ ≤ K * B := by rw [← mul_assoc, mul_comm a 2]; exact mul_le_mul_left (le_max_left _ _) _
  · have hinv : c⁻¹ * (c * H) = H := by
      rw [← mul_assoc, ENNReal.inv_mul_cancel hc.ne' hct.ne, one_mul]
    calc
      B ≤ L + H := hB.1
      _ ≤ b * L + b * (c * H) := add_le_add
        (by simpa only [one_mul] using mul_le_mul_left (le_max_left 1 c⁻¹) L)
        (hinv.ge.trans (mul_le_mul_left (le_max_right 1 c⁻¹) (c * H)))
      _ = b * (L + c * H) := (mul_add _ _ _).symm
      _ ≤ K * (L + c * H) := mul_le_mul_left (le_max_right _ _) _

end SpontaneousStochasticity.Fractional
