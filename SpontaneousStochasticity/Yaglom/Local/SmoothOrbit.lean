module

public import SpontaneousStochasticity.Statements.Defs.Yaglom.EVec
public import Mathlib.Analysis.Distribution.Sobolev
import Mathlib.Analysis.Fourier.FourierTransformDeriv

/-! # Differentiation of a negative-order Sobolev distribution on a smooth translation -/

public section

namespace SpontaneousStochasticity.Yaglom

open FourierTransform MeasureTheory TemperedDistribution VectorFourier
open scoped NNReal ENNReal FourierTransform SchwartzMap LineDeriv Real

variable {d : ℕ}

local notation "E" => EVec d
local notation "L²" => Lp ℂ 2 (volume : Measure E)

/-- Translate a smooth rapidly decreasing function by adding the separation in its argument. -/
@[expose] noncomputable def local_schwartzTranslate (f : 𝓢(E, ℂ)) (y : E) : 𝓢(E, ℂ) :=
  f.compSubConstCLM ℂ (-y)

theorem local_schwartzTranslate_apply (f : 𝓢(E, ℂ)) (y x : E) :
    local_schwartzTranslate f y x = f (x + y) := by
  simp only [local_schwartzTranslate, SchwartzMap.compSubConstCLM_apply,
    sub_neg_eq_add]

private theorem inverse_translate (f : 𝓢(E, ℂ)) (y ξ : E) :
    (𝓕⁻ (local_schwartzTranslate f y)) ξ = (𝐞 (-inner ℝ ξ y) : ℂ) * (𝓕⁻ f) ξ := by
  rw [SchwartzMap.fourierInv_coe, SchwartzMap.fourierInv_coe, Real.fourierInv_eq_fourier_neg,
    Real.fourierInv_eq_fourier_neg]
  have h : (⇑(local_schwartzTranslate f y)) = (⇑f) ∘ fun x => x + y := by
    funext x
    exact local_schwartzTranslate_apply f y x
  rw [h]
  have hf := congrFun (fourierIntegral_comp_add_right Real.fourierChar
    (volume : Measure E) (innerₗ E) (⇑f) y) (-ξ)
  change fourierIntegral 𝐞 volume (innerₗ E) (⇑f ∘ fun x => x + y) (-ξ) =
    (𝐞 (-inner ℝ ξ y) : ℂ) * fourierIntegral 𝐞 volume (innerₗ E) (⇑f) (-ξ)
  simpa only [innerₗ_apply_apply, inner_neg_right, real_inner_comm y ξ, Circle.smul_def,
    smul_eq_mul] using hf

private theorem current_eval_translate_fourier (q : ℝ) (J : 𝓢'(E, ℂ)) (w : L²)
    (hw : besselPotential E ℂ (-q) J = Lp.toTemperedDistribution w)
    (f : 𝓢(E, ℂ)) (y : E) :
    let a := fun ξ : E => Complex.ofReal ((1 + ‖ξ‖ ^ 2) ^ (q / 2))
    J (local_schwartzTranslate f y) = 𝓕 (fun ξ => (𝓕 w : L²) ξ * (a ξ * (𝓕⁻ f) ξ)) y := by
  dsimp only
  have he : J = besselPotential E ℂ q (Lp.toTemperedDistribution w) := by
    rw [← hw, besselPotential_besselPotential_apply, neg_add_cancel, besselPotential_zero,
      ContinuousLinearMap.id_apply]
  have ha : (fun ξ : E => Complex.ofReal ((1 + ‖ξ‖ ^ 2) ^ (q / 2))).HasTemperateGrowth :=
    Complex.ofRealCLM.hasTemperateGrowth.comp
      (Function.hasTemperateGrowth_one_add_norm_sq_rpow E (q / 2))
  rw [he, besselPotential, TemperedDistribution.fourierMultiplierCLM_apply_apply]
  change (𝓕 (Lp.toTemperedDistribution w))
    (SchwartzMap.smulLeftCLM ℂ _ (𝓕⁻ (local_schwartzTranslate f y))) = _
  rw [Lp.fourier_toTemperedDistribution_eq, Lp.toTemperedDistribution_apply, Real.fourier_eq]
  apply integral_congr_ae
  filter_upwards with ξ
  rw [SchwartzMap.smulLeftCLM_apply_apply ha, inverse_translate]
  simp only [Circle.smul_def, smul_eq_mul]
  ring

private theorem current_fourier_moment (q : ℝ) (w : L²) (f : 𝓢(E, ℂ)) (n : ℕ) :
    Integrable (fun ξ : E => ‖ξ‖ ^ n *
      ‖(𝓕 w : L²) ξ * (Complex.ofReal ((1 + ‖ξ‖ ^ 2) ^ (q / 2)) * (𝓕⁻ f) ξ)‖) := by
  let a := fun ξ : E => Complex.ofReal ((1 + ‖ξ‖ ^ 2) ^ (q / 2))
  have ha : a.HasTemperateGrowth := Complex.ofRealCLM.hasTemperateGrowth.comp
    (Function.hasTemperateGrowth_one_add_norm_sq_rpow E (q / 2))
  let p := SchwartzMap.smulLeftCLM ℂ a (𝓕⁻ f)
  have hp (ξ : E) : p ξ = a ξ * (𝓕⁻ f) ξ := SchwartzMap.smulLeftCLM_apply_apply ha _ _
  let b := fun ξ : E => Complex.ofReal ((1 + ‖ξ‖ ^ 2) ^ ((n : ℝ) / 2))
  have hb : b.HasTemperateGrowth := Complex.ofRealCLM.hasTemperateGrowth.comp
    (Function.hasTemperateGrowth_one_add_norm_sq_rpow E ((n : ℝ) / 2))
  let P := SchwartzMap.smulLeftCLM ℂ b p
  have hP (ξ : E) : P ξ = b ξ * p ξ := SchwartzMap.smulLeftCLM_apply_apply hb _ _
  have hdom := (Lp.memLp (𝓕 w)).norm.integrable_mul (P.memLp 2 volume).norm
  refine hdom.mono ?_ (.of_forall fun ξ => ?_)
  · change AEStronglyMeasurable (fun ξ : E => ‖ξ‖ ^ n * ‖(𝓕 w : L²) ξ * (a ξ * (𝓕⁻ f) ξ)‖) volume
    simp_rw [← hp]
    exact (continuous_norm.pow n).aestronglyMeasurable.mul
      ((Lp.aestronglyMeasurable (𝓕 w)).mul p.continuous.aestronglyMeasurable).norm
  · have hh : ‖ξ‖ ^ n ≤ ‖b ξ‖ := by
      rw [show ‖b ξ‖ = (1 + ‖ξ‖ ^ 2) ^ ((n : ℝ) / 2) by
        dsimp only [b]
        rw [Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg (by positivity) _)]]
      rw [← Real.rpow_natCast, div_eq_mul_inv, mul_comm (n : ℝ), Real.rpow_mul (by positivity)]
      exact Real.rpow_le_rpow (norm_nonneg ξ) (by
        rw [show (2 : ℝ)⁻¹ = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow]
        exact Real.le_sqrt_of_sq_le (by linarith)) (Nat.cast_nonneg n)
    rw [← hp, Pi.mul_apply, Real.norm_of_nonneg
      (mul_nonneg (pow_nonneg (norm_nonneg ξ) _) (norm_nonneg _)),
      Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _)), hP, norm_mul, norm_mul]
    calc
      _ = ‖(𝓕 w : L²) ξ‖ * (‖ξ‖ ^ n * ‖p ξ‖) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hh (norm_nonneg _)) (norm_nonneg _)

/-- The translated smooth evaluation is Lipschitz and differentiable, with the spatial
directional derivative in the Schwartz test. -/
theorem local_current_smooth_derivative (q : ℝ) (J : 𝓢'(E, ℂ))
    (hJ : MemSobolev (-q) 2 J) (f : 𝓢(E, ℂ)) :
    ∃ C : ℝ≥0, LipschitzWith C (fun y => (J (local_schwartzTranslate f y)).re) ∧
      ContDiff ℝ 1 (fun y => (J (local_schwartzTranslate f y)).re) ∧
      ∀ y z : E, fderiv ℝ (fun y => (J (local_schwartzTranslate f y)).re) y z =
        (J (local_schwartzTranslate (∂_{z} f) y)).re := by
  obtain ⟨w, hw⟩ := hJ
  let a := fun ξ : E => Complex.ofReal ((1 + ‖ξ‖ ^ 2) ^ (q / 2))
  let p := fun ξ : E => (𝓕 w : L²) ξ * (a ξ * (𝓕⁻ f) ξ)
  have ha : Continuous a := Complex.continuous_ofReal.comp
    (Continuous.rpow_const (by fun_prop) (fun _ => Or.inl (by positivity)))
  have hpm : AEStronglyMeasurable p (volume : Measure E) :=
    (Lp.aestronglyMeasurable (𝓕 w)).mul
      (ha.aestronglyMeasurable.mul (𝓕⁻ f : 𝓢(E, ℂ)).continuous.aestronglyMeasurable)
  have hp : Integrable p := (integrable_norm_iff hpm).mp (by
    simpa only [p, a, pow_zero, one_mul] using current_fourier_moment q w f 0)
  have hp₁ : Integrable (fun ξ : E => ‖ξ‖ * ‖p ξ‖) := by
    simpa only [pow_one] using current_fourier_moment q w f 1
  let Q := fourierSMulRight (innerSL ℝ) p
  have hQ : Integrable Q :=
    ((hp₁.const_mul (2 * Real.pi)).mono (by
      dsimp only [Q, fourierSMulRight]
      exact (aestronglyMeasurable_const (b := -(2 * (Real.pi : ℂ) * Complex.I))).smul
        ((ContinuousLinearMap.smulRightL ℝ E ℂ).aestronglyMeasurable_comp₂
          (innerSL ℝ).continuous.aestronglyMeasurable hpm)) (by
      filter_upwards with ξ
      rw [norm_fourierSMulRight, innerSL_apply_norm, Real.norm_of_nonneg (by positivity), mul_assoc]))
  have hrep (y : E) : J (local_schwartzTranslate f y) = 𝓕 p y :=
    current_eval_translate_fourier q J w hw f y
  let g (y : E) := (J (local_schwartzTranslate f y)).re
  have hg (y : E) : HasFDerivAt g (Complex.reCLM.comp (𝓕 Q y)) y := by
    dsimp only [g]
    simp_rw [hrep]
    exact Complex.reCLM.hasFDerivAt.comp y (Real.hasFDerivAt_fourier hp hp₁ y)
  have hgc : ContDiff ℝ 1 g := by
    have H : ContDiff ℝ 1 (𝓕 p) := Real.contDiff_fourier fun n _ =>
      current_fourier_moment q w f n
    change ContDiff ℝ 1 (fun y => (J (local_schwartzTranslate f y)).re)
    simp_rw [hrep]
    exact Complex.reCLM.contDiff.comp H
  let C : ℝ≥0 := ⟨‖Complex.reCLM‖ * (∫ ξ, ‖Q ξ‖), mul_nonneg (norm_nonneg _) (integral_nonneg fun _ => norm_nonneg _)⟩
  refine ⟨C, lipschitzWith_of_nnnorm_fderiv_le (fun y => (hg y).differentiableAt) ?_,
    hgc, fun y z => ?_⟩
  · intro y
    rw [(hg y).fderiv]
    change ‖Complex.reCLM.comp (𝓕 Q y)‖ ≤ (C : ℝ)
    apply (ContinuousLinearMap.opNorm_comp_le _ _).trans
    exact mul_le_mul_of_nonneg_left
      (norm_fourierIntegral_le_integral_norm Real.fourierChar volume (innerₗ E) Q y)
      (norm_nonneg _)
  · rw [(hg y).fderiv, ContinuousLinearMap.comp_apply, Complex.reCLM_apply,
      current_eval_translate_fourier q J w hw (∂_{z} f) y,
      Real.fourier_continuousLinearMap_apply hQ]
    apply congrArg Complex.re
    apply congrArg (fun h : E → ℂ => 𝓕 h y)
    funext ξ
    have hh : (inner ℝ · z).HasTemperateGrowth := by fun_prop
    rw [SchwartzMap.fourierInv_lineDerivOp_eq]
    simp only [Q, fourierSMulRight_apply, smul_apply, SchwartzMap.smulLeftCLM_apply_apply hh,
      smul_eq_mul, Complex.real_smul, p, a]
    rw [show (innerSL ℝ : E →L[ℝ] E →L[ℝ] ℝ) ξ z = inner ℝ ξ z from rfl]
    ring

end SpontaneousStochasticity.Yaglom
