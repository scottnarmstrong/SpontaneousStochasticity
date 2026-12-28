module

public import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Analysis.Complex.Basic

/-! # Complexification of a real scalar operator on L² -/

public section

namespace SpontaneousStochasticity.Riesz

open MeasureTheory
open scoped ENNReal

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

private noncomputable abbrev realPartL2 : Lp ℂ 2 μ →L[ℝ] Lp ℝ 2 μ :=
  Complex.reCLM.compLpL 2 μ

private noncomputable abbrev imagPartL2 : Lp ℂ 2 μ →L[ℝ] Lp ℝ 2 μ :=
  Complex.imCLM.compLpL 2 μ

private noncomputable abbrev ofRealL2 : Lp ℝ 2 μ →L[ℝ] Lp ℂ 2 μ :=
  Complex.ofRealCLM.compLpL 2 μ

private theorem realPartL2_smul (c : ℂ) (F : Lp ℂ 2 μ) :
    realPartL2 (c • F) = c.re • realPartL2 F - c.im • imagPartL2 F := by
  apply Lp.ext
  filter_upwards [Complex.reCLM.coeFn_compLpL (c • F), Lp.coeFn_smul c F,
    Lp.coeFn_sub (c.re • realPartL2 F) (c.im • imagPartL2 F),
    Lp.coeFn_smul c.re (realPartL2 F), Lp.coeFn_smul c.im (imagPartL2 F),
    Complex.reCLM.coeFn_compLpL F, Complex.imCLM.coeFn_compLpL F]
    with x h₁ h₂ h₃ h₄ h₅ h₆ h₇
  rw [h₁, h₂, h₃, Pi.sub_apply, h₄, h₅]
  simpa only [Pi.smul_apply, smul_eq_mul, Complex.reCLM_apply, Complex.imCLM_apply,
    Complex.mul_re] using congrArg₂ (fun a b : ℝ => c.re * a - c.im * b) h₆.symm h₇.symm

private theorem imagPartL2_smul (c : ℂ) (F : Lp ℂ 2 μ) :
    imagPartL2 (c • F) = c.im • realPartL2 F + c.re • imagPartL2 F := by
  apply Lp.ext
  filter_upwards [Complex.imCLM.coeFn_compLpL (c • F), Lp.coeFn_smul c F,
    Lp.coeFn_add (c.im • realPartL2 F) (c.re • imagPartL2 F),
    Lp.coeFn_smul c.im (realPartL2 F), Lp.coeFn_smul c.re (imagPartL2 F),
    Complex.reCLM.coeFn_compLpL F, Complex.imCLM.coeFn_compLpL F]
    with x h₁ h₂ h₃ h₄ h₅ h₆ h₇
  rw [h₁, h₂, h₃, Pi.add_apply, h₄, h₅]
  simpa only [Pi.smul_apply, smul_eq_mul, Complex.reCLM_apply, Complex.imCLM_apply,
    Complex.mul_im, add_comm, mul_comm] using
    congrArg₂ (fun a b : ℝ => c.im * a + c.re * b) h₆.symm h₇.symm

private noncomputable def rieszComplexScalarRealCLM (T : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ) :
    Lp ℂ 2 μ →L[ℝ] Lp ℂ 2 μ :=
  ofRealL2.comp (T.comp realPartL2) + Complex.I • ofRealL2.comp (T.comp imagPartL2)

private theorem ae_rieszComplexScalarRealCLM (T : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ) (F : Lp ℂ 2 μ) :
    (⇑(rieszComplexScalarRealCLM T F)) =ᵐ[μ]
      fun x => (T (realPartL2 F) x : ℂ) + Complex.I * (T (imagPartL2 F) x : ℂ) := by
  let A := T (realPartL2 F)
  let B := T (imagPartL2 F)
  change ⇑(ofRealL2 A + Complex.I • ofRealL2 B) =ᵐ[μ] _
  filter_upwards [Lp.coeFn_add (ofRealL2 A) (Complex.I • ofRealL2 B),
    Lp.coeFn_smul Complex.I (ofRealL2 B), Complex.ofRealCLM.coeFn_compLpL A,
    Complex.ofRealCLM.coeFn_compLpL B] with x h₁ h₂ h₃ h₄
  rw [h₁, Pi.add_apply, h₂, Pi.smul_apply, h₃, h₄]
  rfl

/-- Apply the real operator separately to the real and imaginary parts. -/
noncomputable def rieszComplexScalarOperator (T : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ) :
    Lp ℂ 2 μ →ₗ[ℂ] Lp ℂ 2 μ where
  toFun := rieszComplexScalarRealCLM T
  map_add' := map_add _
  map_smul' c F := by
    apply Lp.ext
    have h₁ := ae_rieszComplexScalarRealCLM T (c • F)
    simp only [realPartL2_smul, imagPartL2_smul, map_sub, map_add, map_smul T] at h₁
    filter_upwards [h₁, ae_rieszComplexScalarRealCLM T F,
      Lp.coeFn_smul c (rieszComplexScalarRealCLM T F),
      Lp.coeFn_sub (c.re • T (realPartL2 F)) (c.im • T (imagPartL2 F)),
      Lp.coeFn_add (c.im • T (realPartL2 F)) (c.re • T (imagPartL2 F)),
      Lp.coeFn_smul c.re (T (realPartL2 F)), Lp.coeFn_smul c.im (T (imagPartL2 F)),
      Lp.coeFn_smul c.im (T (realPartL2 F)), Lp.coeFn_smul c.re (T (imagPartL2 F))]
      with x ha hb hc hd he hf hg hh hi
    change rieszComplexScalarRealCLM T (c • F) x = (c • rieszComplexScalarRealCLM T F) x
    rw [ha, hc, Pi.smul_apply, hb, hd, he, Pi.sub_apply, Pi.add_apply, hf, hg, hh, hi]
    apply Complex.ext <;>
      simp only [Pi.smul_apply, smul_eq_mul, Complex.add_re, Complex.add_im, Complex.mul_re,
        Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im] <;> ring

theorem continuous_rieszComplexScalarOperator (T : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ) :
    Continuous (rieszComplexScalarOperator T) :=
  (rieszComplexScalarRealCLM T).continuous

/-- Pointwise real and imaginary parts of the complexified operator. -/
theorem ae_rieszComplexScalarOperator (T : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ) (F : Lp ℂ 2 μ) :
    (⇑(rieszComplexScalarOperator T F)) =ᵐ[μ] fun x =>
      (T (Complex.reCLM.compLpL 2 μ F) x : ℂ) +
        Complex.I * (T (Complex.imCLM.compLpL 2 μ F) x : ℂ) :=
  ae_rieszComplexScalarRealCLM T F

/-- Real inputs give exactly the real operator after complexification. -/
theorem ae_rieszComplexScalarOperator_ofReal (T : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ) (F : Lp ℝ 2 μ) :
    (⇑(rieszComplexScalarOperator T (Complex.ofRealCLM.compLpL 2 μ F))) =ᵐ[μ]
      fun x => (T F x : ℂ) := by
  have hre : realPartL2 (ofRealL2 F) = F := by
    apply Lp.ext
    filter_upwards [Complex.reCLM.coeFn_compLpL (ofRealL2 F),
      Complex.ofRealCLM.coeFn_compLpL F] with x h₁ h₂
    rw [h₁, h₂]
    rfl
  have him : imagPartL2 (ofRealL2 F) = 0 := by
    apply Lp.ext
    filter_upwards [Complex.imCLM.coeFn_compLpL (ofRealL2 F),
      Complex.ofRealCLM.coeFn_compLpL F, Lp.coeFn_zero ℝ 2 μ] with x h₁ h₂ h₃
    rw [h₁, h₂, h₃]
    rfl
  have h := ae_rieszComplexScalarRealCLM T (ofRealL2 F)
  rw [hre, him, map_zero] at h
  filter_upwards [h, Lp.coeFn_zero ℝ 2 μ] with x h₁ h₂
  change rieszComplexScalarRealCLM T (ofRealL2 F) x = _
  rw [h₁, h₂]
  simp

end SpontaneousStochasticity.Riesz
