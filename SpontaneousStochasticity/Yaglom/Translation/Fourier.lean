module

public import SpontaneousStochasticity.Statements.Defs.Yaglom.EVec
public import SpontaneousStochasticity.Statements.Defs.HasSobolevNormLE
import SpontaneousStochasticity.Fractional.Translation
import SpontaneousStochasticity.Fractional.BesselNorm

/-! Lebesgue translations in the Fourier representation of Bessel norms. -/

public section

namespace SpontaneousStochasticity.Yaglom

open Homogenization MeasureTheory TemperedDistribution FourierTransform
open scoped ENNReal FourierTransform

private noncomputable def translateComplex {d : ℕ} (y : EVec d)
    (u : Lp ℂ 2 (volume : Measure (EVec d))) :=
  Lp.compMeasurePreserving (fun x => x + y) (measurePreserving_add_right volume y) u

private theorem translateComplex_rep {d : ℕ} {u : Lp ℂ 2 (volume : Measure (EVec d))}
    {f : Vec d → ℝ} (hf : ∀ᵐ x ∂(volume : Measure (EVec d)),
      u x = Complex.ofReal (f (WithLp.ofLp x))) (y : EVec d) :
    ∀ᵐ x ∂(volume : Measure (EVec d)),
      translateComplex y u x = Complex.ofReal (f (WithLp.ofLp x + WithLp.ofLp y)) := by
  let m := measurePreserving_add_right (volume : Measure (EVec d)) y
  filter_upwards [Lp.coeFn_compMeasurePreserving u m,
    m.quasiMeasurePreserving.ae_eq_comp hf] with x h₁ h₂
  exact h₁.trans h₂

private theorem hasSobolevNormLE_translate {d : ℕ} {s C : ℝ} {u : Vec d → ℝ}
    (hu : HasSobolevNormLE s u C) (y : EVec d) :
    HasSobolevNormLE s (fun x => u (x + WithLp.ofLp y)) C := by
  obtain ⟨f, g, hf, hg, hC⟩ := hu
  refine ⟨translateComplex y f, translateComplex y g, translateComplex_rep hf y, ?_, ?_⟩
  · apply (Fractional.besselPotential_eq_lp_iff_ae_fourier s _ _).mpr
    filter_upwards [Fractional.fourier_translate_ae y f, Fractional.fourier_translate_ae y g,
      (Fractional.besselPotential_eq_lp_iff_ae_fourier s f g).mp hg] with ξ h₁ h₂ h₃
    change (𝓕 (translateComplex y f) : Lp ℂ 2 (volume : Measure (EVec d))) ξ = _ at h₁
    change (𝓕 (translateComplex y g) : Lp ℂ 2 (volume : Measure (EVec d))) ξ = _ at h₂
    rw [h₂, h₁, h₃]
    ring
  · exact (Lp.norm_compMeasurePreserving g _).trans_le hC

/-- Translations preserve every Bessel-potential norm bound. -/
theorem hasSobolevNormLE_translate_iff {d : ℕ} (s C : ℝ) (u : Vec d → ℝ) (y : EVec d) :
    HasSobolevNormLE s (fun x => u (x + WithLp.ofLp y)) C ↔
      HasSobolevNormLE s u C := by
  constructor
  · intro h
    have he (x : Vec d) : x + WithLp.ofLp (-y) + WithLp.ofLp y = x := by
      change x + -WithLp.ofLp y + WithLp.ofLp y = x
      rw [add_assoc, neg_add_cancel, add_zero]
    simpa only [he] using hasSobolevNormLE_translate h (-y)
  · exact fun h => hasSobolevNormLE_translate h y

private theorem norm_phase_sub_one_le {d : ℕ} (a : ℝ) (ha : 0 ≤ a) (ha' : a ≤ 1)
    (y ξ : EVec d) :
    ‖Fractional.translationPhase y ξ - 1‖ ≤ 2 * |2 * Real.pi * inner ℝ y ξ| ^ a := by
  let t := 2 * Real.pi * inner ℝ y ξ
  by_cases ht : |t| ≤ 1
  · have hn : ‖(t : ℂ) * Complex.I‖ = |t| := by
      rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
    have h := Complex.norm_exp_sub_one_le (hn.trans_le ht)
    rw [hn] at h
    apply h.trans
    have hrs : |t| ≤ |t| ^ a := by
      simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge'
        (abs_nonneg t) ht ha ha'
    exact mul_le_mul_of_nonneg_left hrs (by norm_num)
  · calc
      _ ≤ ‖Fractional.translationPhase y ξ‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
      _ = 2 := by rw [Fractional.norm_translationPhase, norm_one]; norm_num
      _ ≤ 2 * |t| ^ a := by
        have h := Real.one_le_rpow (le_of_lt (lt_of_not_ge ht)) ha
        linarith

private theorem norm_phase_sub_le {d : ℕ} (a : ℝ) (ha : 0 ≤ a) (ha' : a ≤ 1)
    (y y' ξ : EVec d) :
    ‖Fractional.translationPhase y ξ - Fractional.translationPhase y' ξ‖ ≤
      (2 * (2 * Real.pi) ^ a * ‖y - y'‖ ^ a) * ‖ξ‖ ^ a := by
  have hphase : Fractional.translationPhase y ξ =
      Fractional.translationPhase (y - y') ξ * Fractional.translationPhase y' ξ := by
    simp only [Fractional.translationPhase, Real.fourierChar_apply, ← Complex.exp_add,
      inner_sub_left]
    congr 1
    push_cast
    ring
  rw [hphase, ← sub_one_mul, norm_mul, Fractional.norm_translationPhase, mul_one]
  refine (norm_phase_sub_one_le a ha ha' _ _).trans ?_
  rw [abs_mul, abs_of_nonneg (show 0 ≤ 2 * Real.pi by positivity)]
  have h := Real.rpow_le_rpow (abs_nonneg _) (abs_real_inner_le_norm (y - y') ξ) ha
  rw [Real.mul_rpow (norm_nonneg _) (norm_nonneg _)] at h
  rw [Real.mul_rpow (by positivity) (abs_nonneg _)]
  calc
    _ ≤ 2 * ((2 * Real.pi) ^ a * (‖y - y'‖ ^ a * ‖ξ‖ ^ a)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h (by positivity)) (by norm_num)
    _ = _ := by ring

private theorem weighted_phase_sub_le {d : ℕ} {s : ℝ} (ha : 0 ≤ 2 * s - 1)
    (ha' : 2 * s - 1 ≤ 1) (y y' ξ : EVec d) :
    (1 + ‖ξ‖ ^ 2) ^ ((1 - s) / 2) *
        ‖Fractional.translationPhase y ξ - Fractional.translationPhase y' ξ‖ ≤
      (2 * (2 * Real.pi) ^ (2 * s - 1) * ‖y - y'‖ ^ (2 * s - 1)) *
        (1 + ‖ξ‖ ^ 2) ^ (s / 2) := by
  let b := 1 + ‖ξ‖ ^ 2
  let A := 2 * (2 * Real.pi) ^ (2 * s - 1) * ‖y - y'‖ ^ (2 * s - 1)
  have hξ : ‖ξ‖ ^ (2 * s - 1) ≤ b ^ ((2 * s - 1) / 2) := by
    rw [div_eq_mul_inv, mul_comm (2 * s - 1), Real.rpow_mul (by positivity)]
    apply Real.rpow_le_rpow (norm_nonneg _) _ ha
    rw [show (2 : ℝ)⁻¹ = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow]
    exact Real.le_sqrt_of_sq_le (by dsimp [b]; linarith)
  change b ^ ((1 - s) / 2) * _ ≤ A * b ^ (s / 2)
  calc
    _ ≤ b ^ ((1 - s) / 2) * (A * ‖ξ‖ ^ (2 * s - 1)) :=
      mul_le_mul_of_nonneg_left (norm_phase_sub_le _ ha ha' _ _ _) (by positivity)
    _ ≤ b ^ ((1 - s) / 2) * (A * b ^ ((2 * s - 1) / 2)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hξ (by positivity)) (by positivity)
    _ = _ := by
      rw [mul_left_comm, ← Real.rpow_add (by positivity), show (1 - s) / 2 + (2 * s - 1) / 2 = s / 2 by ring]

/-- Difference of translations for the Fourier phase with frequency factor 2π. -/
theorem hasSobolevNormLE_translate_sub {d : ℕ} {s C : ℝ} (hs₀ : 1 / 2 < s) (hs₁ : s < 1)
    (u : Vec d → ℝ) (hu : HasSobolevNormLE s u C) (y y' : EVec d) :
    HasSobolevNormLE (1 - s) (fun x => u (x + WithLp.ofLp y) - u (x + WithLp.ofLp y'))
      (2 * Real.rpow (2 * Real.pi) (2 * s - 1) * Real.rpow ‖y - y'‖ (2 * s - 1) * C) := by
  let L := Lp ℂ 2 (volume : Measure (EVec d))
  let A := 2 * (2 * Real.pi) ^ (2 * s - 1) * ‖y - y'‖ ^ (2 * s - 1)
  have hA : 0 ≤ A := by positivity
  obtain ⟨f, g, hf, hg, hC⟩ := hu
  let h : L := translateComplex y f - translateComplex y' f
  let F : EVec d → ℂ := fun ξ =>
    Complex.ofReal ((1 + ‖ξ‖ ^ 2) ^ ((1 - s) / 2)) * (𝓕 h : L) ξ
  have hF : AEStronglyMeasurable F volume := by
    apply AEStronglyMeasurable.mul _ (Lp.aestronglyMeasurable _)
    have hc : Continuous (fun ξ : EVec d => (1 + ‖ξ‖ ^ 2) ^ ((1 - s) / 2)) :=
      Continuous.rpow_const (by fun_prop) fun ξ => Or.inl (by positivity)
    exact (Complex.continuous_ofReal.comp hc).aestronglyMeasurable
  have hpoint : ∀ᵐ ξ ∂(volume : Measure (EVec d)), ‖F ξ‖ ≤ A * ‖(𝓕 g : L) ξ‖ := by
    have hsub : (𝓕 h : L) = (𝓕 (translateComplex y f) : L) - 𝓕 (translateComplex y' f) :=
      map_sub (Lp.fourierTransformₗᵢ (EVec d) ℂ) _ _
    filter_upwards [Lp.coeFn_sub (𝓕 (translateComplex y f) : L) (𝓕 (translateComplex y' f)),
      Fractional.fourier_translate_ae y f, Fractional.fourier_translate_ae y' f,
      (Fractional.besselPotential_eq_lp_iff_ae_fourier s f g).mp hg] with ξ h₁ h₂ h₃ h₄
    change ‖Complex.ofReal ((1 + ‖ξ‖ ^ 2) ^ ((1 - s) / 2)) * (𝓕 h : L) ξ‖ ≤ _
    rw [hsub, h₁, Pi.sub_apply]
    change (𝓕 (translateComplex y f) : L) ξ = _ at h₂
    change (𝓕 (translateComplex y' f) : L) ξ = _ at h₃
    rw [h₂, h₃, ← sub_mul, h₄]
    simp only [norm_mul, Complex.norm_real]
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (by positivity) _),
      Real.norm_of_nonneg (Real.rpow_nonneg (by positivity) _), ← mul_assoc, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (weighted_phase_sub_le (s := s) (by linarith) (by linarith)
      y y' ξ) (norm_nonneg _)
  have hC₀ : 0 ≤ C := (norm_nonneg g).trans hC
  have hLp : eLpNorm F 2 volume ≤ ENNReal.ofReal (A * C) := by
    have hgNorm : eLpNorm (⇑(𝓕 g : L)) 2 volume = ENNReal.ofReal ‖g‖ := by
      rw [← Lp.norm_fourier_eq g, Lp.norm_def, ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top _)]
    calc
      _ ≤ ENNReal.ofReal A * eLpNorm (⇑(𝓕 g : L)) 2 volume :=
        eLpNorm_le_mul_eLpNorm_of_ae_le_mul hF hpoint 2
      _ = ENNReal.ofReal (A * ‖g‖) := by rw [hgNorm, ENNReal.ofReal_mul hA]
      _ ≤ ENNReal.ofReal (A * C) := ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hC hA)
  have hsq (ξ : EVec d) : ‖F ξ‖ₑ ^ (2 : ℕ) =
      ENNReal.ofReal ((1 + ‖ξ‖ ^ 2) ^ (1 - s)) * ‖(𝓕 h : L) ξ‖ₑ ^ (2 : ℕ) := by
    dsimp only [F]
    rw [enorm_mul, mul_pow, ← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg (by positivity),
      ← ENNReal.ofReal_pow (by positivity), ← Real.rpow_mul_natCast (by positivity)]
    norm_num
  have hB := (Fractional.exists_besselPotential_eq_lp_norm_le_iff (1 - s) h
    (mul_nonneg hA hC₀)).mpr (by
      rw [← lintegral_congr hsq, Fractional.lintegral_enorm_sq_eq_eLpNorm_sq volume F hF]
      exact pow_le_pow_left' hLp _)
  obtain ⟨j, hj, hjC⟩ := hB
  refine ⟨h, j, ?_, hj, hjC⟩
  filter_upwards [Lp.coeFn_sub (translateComplex y f) (translateComplex y' f),
    translateComplex_rep hf y, translateComplex_rep hf y'] with x h₁ h₂ h₃
  change (translateComplex y f - translateComplex y' f) x = _
  rw [h₁, Pi.sub_apply, h₂, h₃, Complex.ofReal_sub]

end SpontaneousStochasticity.Yaglom
