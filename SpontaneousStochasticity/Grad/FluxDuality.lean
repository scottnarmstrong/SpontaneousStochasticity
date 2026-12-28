module

public import SpontaneousStochasticity.Grad.StationarySmoothing
import Mathlib.MeasureTheory.Function.AEEqOfIntegral
import Mathlib.MeasureTheory.Function.StronglyMeasurable.Inner

/-! # Duality between stationary tests and realized fluxes

Fubini and the measure-preserving shifts transfer the bounded sample
observable to the other side of a gradient-generator test.
-/

public section

namespace SpontaneousStochasticity.Grad

open Algsuperdiff.Frozen.Assumptions Homogenization MeasureTheory Filter
open scoped ENNReal InnerProductSpace

variable {d : ℕ} {gamma cstar : ℝ} {P : ProbabilityMeasure (ShellSequence d)}

private theorem measurable_inner_grad {X : Type*} [MeasurableSpace X]
    {f g : X → HilbertVec d} (hf : Measurable f) (hg : Measurable g) :
    Measurable (fun x => ⟪f x, g x⟫_ℝ) :=
  (hf.stronglyMeasurable.inner hg.stronglyMeasurable).measurable

private theorem integral_shell_translate (hP : ShellLaw d gamma cstar P)
    {f : ShellSequence d → ℝ} (hf : Measurable f) (y : Vec d) :
    (∫ j, shellRealization f j y ∂P.toMeasure) = ∫ j, f j ∂P.toMeasure := by
  have hm := Ergodic.shellLaw_measurePreserving_translate hP y
  change (∫ j, f (ShellField.translateSequence y j) ∂P.toMeasure) = _
  rw [← integral_map hm.measurable.aemeasurable hf.stronglyMeasurable.aestronglyMeasurable, hm.map_eq]

private theorem shell_translate_opposite (y : Vec d) (j : ShellSequence d) :
    ShellField.translateSequence (-y) (ShellField.translateSequence y j) = j := by
  funext k
  apply ShellField.ext
  intro x
  simp only [ShellField.translateSequence_apply, ShellField.translate_apply, add_assoc,
    neg_add_cancel, add_zero]

/-- The reflected stationary flux integrand is integrable on the product space. -/
theorem integrable_shell_reflected_flux_kernel (hP : ShellLaw d gamma cstar P)
    {Φ : ShellSequence d → HilbertVec d} (hΦ : Measurable Φ) (hiΦ : Integrable Φ P.toMeasure)
    {K : Vec d → HilbertVec d} (hK : Measurable K) (hiK : Integrable K)
    {g : ShellSequence d → ℝ} (hg : Measurable g) {B : ℝ} (hB : ∀ ω, ‖g ω‖ ≤ B) :
    Integrable (fun p : Vec d × ShellSequence d =>
      g p.2 * ⟪shellRealization Φ p.2 (-p.1), K p.1⟫_ℝ) (volume.prod P.toMeasure) := by
  let f (y : Vec d) (ω : ShellSequence d) := g ω * ⟪shellRealization Φ ω (-y), K y⟫_ℝ
  have hm : Measurable (Function.uncurry f) := by
    exact (hg.comp measurable_snd).mul
      (measurable_inner_grad ((measurable_shellRealization hΦ).comp
        (measurable_snd.prodMk (measurable_neg.comp measurable_fst)))
        (hK.comp measurable_fst))
  have hi (y : Vec d) : Integrable (fun ω => shellRealization Φ ω (-y)) P.toMeasure := by
    let T := ShellField.translateSequence (-y)
    have hT := Ergodic.shellLaw_measurePreserving_translate hP (-y)
    have he : Integrable Φ (Measure.map T P.toMeasure) := hT.map_eq.symm ▸ hiΦ
    exact (integrable_map_measure he.aestronglyMeasurable hT.measurable.aemeasurable).1 he
  have hb (y : Vec d) : ∀ ω, ‖f y ω‖ ≤ (B * ‖K y‖) * ‖shellRealization Φ ω (-y)‖ := by
    intro ω
    rw [show f y ω = g ω * ⟪shellRealization Φ ω (-y), K y⟫_ℝ from rfl, norm_mul]
    have hB₀ : 0 ≤ B := (norm_nonneg _).trans (hB ω)
    calc
      _ ≤ B * (‖shellRealization Φ ω (-y)‖ * ‖K y‖) :=
        mul_le_mul (hB ω) (norm_inner_le_norm _ _) (norm_nonneg _) hB₀
      _ = _ := by ring
  refine (integrable_prod_iff hm.stronglyMeasurable.aestronglyMeasurable).2 ⟨?_, ?_⟩
  · exact Eventually.of_forall fun y => ((hi y).norm.const_mul (B * ‖K y‖)).mono'
      (hm.comp measurable_prodMk_left).stronglyMeasurable.aestronglyMeasurable
      (Eventually.of_forall (hb y))
  · apply (hiK.norm.const_mul (B * ∫ ω, ‖Φ ω‖ ∂P.toMeasure)).mono'
    · exact hm.stronglyMeasurable.norm.integral_prod_right'.aestronglyMeasurable
    · exact Eventually.of_forall fun y => by
        rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
        have hle := integral_mono_of_nonneg (Eventually.of_forall (fun _ => norm_nonneg _))
          ((hi y).norm.const_mul (B * ‖K y‖)) (Eventually.of_forall (hb y))
        rw [integral_const_mul] at hle
        change (∫ ω, ‖f y ω‖ ∂P.toMeasure) ≤ _
        have hh := integral_shell_translate hP hΦ.norm (-y)
        change (∫ ω, ‖shellRealization Φ ω (-y)‖ ∂P.toMeasure) =
          ∫ ω, ‖Φ ω‖ ∂P.toMeasure at hh
        rw [hh] at hle
        linarith only [hle, show B * ‖K y‖ * (∫ ω, ‖Φ ω‖ ∂P.toMeasure) =
          B * (∫ ω, ‖Φ ω‖ ∂P.toMeasure) * ‖K y‖ by ring]

/-- Fubini identity for the generator test, with the reflected variable of integration
written as `y = -x`. -/
theorem integral_inner_shellSmoothedGradient (hP : ShellLaw d gamma cstar P)
    {Φ : ShellSequence d → HilbertVec d} (hΦ : Measurable Φ) (hiΦ : Integrable Φ P.toMeasure)
    {g : ShellSequence d → ℝ} (hg : Measurable g) {B : ℝ} (hB : ∀ ω, ‖g ω‖ ≤ B)
    {ψ : Vec d → ℝ} (hψ : ContDiff ℝ 1 ψ) (hc : HasCompactSupport ψ) :
    (∫ ω, ⟪Φ ω, shellSmoothedGradient g ψ ω⟫_ℝ ∂P.toMeasure) =
      -(∫ ω, g ω * (∫ y, ⟪shellRealization Φ ω (-y), shellKernelGradient ψ y⟫_ℝ)
        ∂P.toMeasure) := by
  let K := shellKernelGradient ψ
  have hK := continuous_shellKernelGradient hψ
  have hiK : Integrable K := hK.integrable_of_hasCompactSupport (hasCompactSupport_shellKernelGradient hc)
  let f (y : Vec d) (ω : ShellSequence d) := shellRealization g ω y * ⟪Φ ω, K y⟫_ℝ
  have hfi : Integrable (Function.uncurry f) (volume.prod P.toMeasure) := by
    apply ((hiK.norm.const_mul B).smul_prod hiΦ.norm).mono'
    · exact (((measurable_shellRealization hg).comp measurable_swap).mul
        (measurable_inner_grad (hΦ.comp measurable_snd) (hK.measurable.comp measurable_fst))).stronglyMeasurable.aestronglyMeasurable
    · refine Eventually.of_forall fun ⟨y, ω⟩ => ?_
      change ‖shellRealization g ω y * ⟪Φ ω, K y⟫_ℝ‖ ≤ B * ‖K y‖ * ‖Φ ω‖
      rw [norm_mul, mul_assoc, mul_comm ‖K y‖]
      exact mul_le_mul (hB _) (norm_inner_le_norm _ _) (norm_nonneg _) ((norm_nonneg _).trans (hB ω))
  have hr := integrable_shell_reflected_flux_kernel hP hΦ hiΦ hK.measurable hiK hg hB
  have he (ω : ShellSequence d) :
      ⟪Φ ω, shellSmoothedGradient g ψ ω⟫_ℝ = -∫ y, f y ω := by
    have hh : Integrable (fun y => shellRealization g ω y • K y) := by
      apply (hiK.norm.const_mul B).mono'
      · exact (((measurable_shellRealization hg).comp measurable_prodMk_left).smul
          hK.measurable).stronglyMeasurable.aestronglyMeasurable
      · exact Eventually.of_forall fun y => by
          rw [norm_smul]
          exact mul_le_mul_of_nonneg_right (hB _) (norm_nonneg _)
    change ⟪Φ ω, -(∫ y, shellRealization g ω y • K y)⟫_ℝ = _
    rw [inner_neg_right, ← integral_inner hh]
    simp only [f, real_inner_smul_right]
  simp_rw [he, integral_neg]
  congr 1
  rw [← integral_integral_swap hfi]
  simp_rw [← integral_const_mul]
  have hswap := (integral_integral_swap
    (f := fun y ω => g ω * ⟪shellRealization Φ ω (-y), K y⟫_ℝ) hr).symm
  rw [hswap]
  apply integral_congr_ae
  refine Eventually.of_forall fun y => ?_
  let g' (ω : ShellSequence d) := g ω * ⟪shellRealization Φ ω (-y), K y⟫_ℝ
  have hg' : Measurable g' := hg.mul
    (measurable_inner_grad ((measurable_shellRealization hΦ).comp
      (measurable_id.prodMk measurable_const)) measurable_const)
  change (∫ ω, f y ω ∂P.toMeasure) = ∫ ω, g' ω ∂P.toMeasure
  rw [← integral_shell_translate hP hg' y]
  apply integral_congr_ae
  exact Eventually.of_forall fun ω => by
    change f y ω = g (ShellField.translateSequence y ω) *
      ⟪Φ (ShellField.translateSequence (-y) (ShellField.translateSequence y ω)), K y⟫_ℝ
    rw [shell_translate_opposite]
    rfl

/-- Testing against all bounded sample observables forces the reflected
spatial test of the realized flux to vanish almost surely, for each fixed test. -/
theorem ae_reflected_flux_test_eq_zero (hP : ShellLaw d gamma cstar P)
    {Φ : ShellSequence d → HilbertVec d} (hΦ : Measurable Φ) (hiΦ : Integrable Φ P.toMeasure)
    {ψ : Vec d → ℝ} (hψ : ContDiff ℝ 1 ψ) (hc : HasCompactSupport ψ)
    (htest : ∀ (g : ShellSequence d → ℝ), Measurable g → (∃ B : ℝ, ∀ ω, ‖g ω‖ ≤ B) →
       (∫ ω, ⟪Φ ω, shellSmoothedGradient g ψ ω⟫_ℝ ∂P.toMeasure) = 0) :
    ∀ᵐ ω ∂P.toMeasure,
      (∫ y, ⟪shellRealization Φ ω (-y), shellKernelGradient ψ y⟫_ℝ) = 0 := by
  let K := shellKernelGradient ψ
  have hK := continuous_shellKernelGradient hψ
  have hiK : Integrable K := hK.integrable_of_hasCompactSupport (hasCompactSupport_shellKernelGradient hc)
  have hc₁ (_ : ShellSequence d) : ‖(1 : ℝ)‖ ≤ 1 := by simp
  have hf : Integrable (fun ω => ∫ y, ⟪shellRealization Φ ω (-y), K y⟫_ℝ) P.toMeasure := by
    have h := integrable_shell_reflected_flux_kernel hP hΦ hiΦ hK.measurable hiK
      (g := fun _ => 1) measurable_const hc₁
    simpa only [one_mul] using h.integral_prod_right
  apply hf.ae_eq_zero_of_forall_setIntegral_eq_zero
  intro s hs _
  let g := s.indicator (fun _ : ShellSequence d => (1 : ℝ))
  have hg : Measurable g := measurable_const.indicator hs
  have hb (ω : ShellSequence d) : ‖g ω‖ ≤ 1 := by
    by_cases h : ω ∈ s
    · simp [g, Set.indicator_of_mem h]
    · simp [g, Set.indicator_of_notMem h]
  have h := (htest g hg ⟨1, hb⟩).symm.trans
    (integral_inner_shellSmoothedGradient hP hΦ hiΦ hg hb hψ hc)
  have he (ω : ShellSequence d) :
      g ω * (∫ y, ⟪shellRealization Φ ω (-y), K y⟫_ℝ) =
        s.indicator (fun ω => ∫ y, ⟪shellRealization Φ ω (-y), K y⟫_ℝ) ω := by
    by_cases hmem : ω ∈ s
    · simp [g, Set.indicator_of_mem hmem]
    · simp [g, Set.indicator_of_notMem hmem]
  exact neg_eq_zero.mp (by simpa only [K, he, integral_indicator hs] using h.symm)

/-- A fixed compactly supported smooth spatial test has zero pairing with
almost every realization of a flux satisfying the stationary test identity. -/
theorem ae_spatial_flux_test_eq_zero (hP : ShellLaw d gamma cstar P)
    {Φ : ShellSequence d → HilbertVec d} (hΦ : Measurable Φ) (hiΦ : Integrable Φ P.toMeasure)
    (htest : ∀ (g : ShellSequence d → ℝ), Measurable g → (∃ B : ℝ, ∀ ω, ‖g ω‖ ≤ B) →
       ∀ ψ : Vec d → ℝ, ContDiff ℝ (⊤ : ℕ∞) ψ → HasCompactSupport ψ →
         (∫ ω, ⟪Φ ω, shellSmoothedGradient g ψ ω⟫_ℝ ∂P.toMeasure) = 0)
    {φ : Vec d → ℝ} (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hc : HasCompactSupport φ) :
    ∀ᵐ ω ∂P.toMeasure, (∫ x, ⟪shellRealization Φ ω x, shellKernelGradient φ x⟫_ℝ) = 0 := by
  let ψ : Vec d → ℝ := φ ∘ Neg.neg
  have hψ := hφ.comp (contDiff_id.neg : ContDiff ℝ (⊤ : ℕ∞) (Neg.neg : Vec d → Vec d))
  have hψc : HasCompactSupport ψ := hc.comp_homeomorph (Homeomorph.neg (Vec d))
  have h₁ : ContDiff ℝ 1 φ := hφ.of_le (by simp)
  have he (y : Vec d) : shellKernelGradient ψ y = -shellKernelGradient φ (-y) := by
    have hd := ((h₁.differentiable one_ne_zero).differentiableAt.hasFDerivAt
      (x := -y)).comp y (hasFDerivAt_id y).neg
    apply HilbertVec.ext
    intro i
    change fderiv ℝ ψ y (basisVec i) = -(fderiv ℝ φ (-y) (basisVec i))
    rw [hd.fderiv]
    simp only [ContinuousLinearMap.comp_apply, neg_apply, ContinuousLinearMap.id_apply, map_neg]
  filter_upwards [ae_reflected_flux_test_eq_zero hP hΦ hiΦ (hψ.of_le (by simp)) hψc
    (fun g hg hb => htest g hg hb ψ hψ hψc)] with ω hω
  change (∫ y, ⟪shellRealization Φ ω (-y), shellKernelGradient ψ y⟫_ℝ) = 0 at hω
  simp only [he, inner_neg_right, integral_neg, neg_eq_zero] at hω
  exact ((Measure.measurePreserving_neg (volume : Measure (Vec d))).integral_comp
    measurableEmbedding_neg (fun x => ⟪shellRealization Φ ω x, shellKernelGradient φ x⟫_ℝ)).symm.trans hω

end SpontaneousStochasticity.Grad
