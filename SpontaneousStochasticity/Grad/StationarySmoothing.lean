module

public import SpontaneousStochasticity.Grad.Realization
public import Homogenization.Ambient.HilbertFinite
public import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.MeasureTheory.Function.L2Space

/-! # Smoothed stationary observables These are the convolution and gradient generators from Section
4, with the negative sign coming from differentiation of the kernel. -/

public section

namespace SpontaneousStochasticity.Grad

open Homogenization Algsuperdiff.Frozen.Assumptions MeasureTheory
  ContinuousLinearMap Filter
open scoped Convolution ENNReal

variable {d : ℕ} {gamma cstar : ℝ} {P : ProbabilityMeasure (ShellSequence d)}

/-- Average shifts of a scalar observable against a spatial kernel. -/
@[expose] noncomputable def shellKernelAverage
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (K : Vec d → E) (g : ShellSequence d → ℝ) (ω : ShellSequence d) : E :=
  ∫ y, shellRealization g ω y • K y

/-- The spatial gradient of a scalar kernel in the Hilbert vector carrier. -/
@[expose] noncomputable def shellKernelGradient (ψ : Vec d → ℝ) (y : Vec d) : HilbertVec d :=
  HilbertVec.ofVec (fun i => fderiv ℝ ψ y (basisVec i))

/-- The bounded stationary potential generators (Dg_ψ) from Section 4. -/
@[expose] noncomputable def shellSmoothedGradient
    (g : ShellSequence d → ℝ) (ψ : Vec d → ℝ) (ω : ShellSequence d) : HilbertVec d :=
  -shellKernelAverage (shellKernelGradient ψ) g ω

theorem continuous_shellKernelGradient {ψ : Vec d → ℝ} (hψ : ContDiff ℝ 1 ψ) :
    Continuous (shellKernelGradient ψ) := by
  apply (HilbertVec.ofVecL d).continuous.comp
  apply continuous_pi
  intro i
  exact (ContinuousLinearMap.apply ℝ ℝ (basisVec i)).continuous.comp
    (hψ.continuous_fderiv one_ne_zero)

theorem hasCompactSupport_shellKernelGradient {ψ : Vec d → ℝ} (hψ : HasCompactSupport ψ) :
    HasCompactSupport (shellKernelGradient ψ) := by
  apply hψ.fderiv (𝕜 := ℝ) |>.mono
  intro x hx
  by_contra hn
  apply hx
  simp only [Function.mem_support, not_not] at hn
  rw [shellKernelGradient, hn]
  rfl

theorem measurable_shellKernelAverage
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
    [BorelSpace E] [SecondCountableTopology E]
    {K : Vec d → E} (hK : Measurable K) {g : ShellSequence d → ℝ} (hg : Measurable g) :
    Measurable (shellKernelAverage K g) := by
  exact ((measurable_shellRealization hg).smul (hK.comp measurable_snd)
    |>.stronglyMeasurable.integral_prod_right').measurable

theorem norm_shellKernelAverage_le
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K : Vec d → E} (hK : Integrable K) {g : ShellSequence d → ℝ} {B : ℝ}
    (hB : ∀ ω, ‖g ω‖ ≤ B) (ω : ShellSequence d) :
    ‖shellKernelAverage K g ω‖ ≤ B * ∫ y, ‖K y‖ := by
  rw [← integral_const_mul]
  apply norm_integral_le_of_norm_le (hK.norm.const_mul B)
  exact ae_of_all _ fun y => by
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_right (hB _) (norm_nonneg _)

theorem memLp_shellSmoothedGradient {g : ShellSequence d → ℝ} (hg : Measurable g)
    {B : ℝ} (hB : ∀ ω, ‖g ω‖ ≤ B) {ψ : Vec d → ℝ} (hψ : ContDiff ℝ 1 ψ)
    (hc : HasCompactSupport ψ) :
    MemLp (shellSmoothedGradient g ψ) 2 P.toMeasure := by
  have hK := continuous_shellKernelGradient hψ
  have hK' : Integrable (shellKernelGradient ψ) := hK.integrable_of_hasCompactSupport (hasCompactSupport_shellKernelGradient hc)
  apply MemLp.of_bound (measurable_shellKernelAverage hK.measurable hg).neg.stronglyMeasurable.aestronglyMeasurable
    (B * ∫ y, ‖shellKernelGradient ψ y‖)
  exact ae_of_all _ fun ω => by
    change ‖-shellKernelAverage (shellKernelGradient ψ) g ω‖ ≤ _
    rw [norm_neg]
    exact norm_shellKernelAverage_le hK' hB ω

private theorem shellRealization_translate (g : ShellSequence d → ℝ)
    (ω : ShellSequence d) (x y : Vec d) :
    shellRealization g (ShellField.translateSequence x ω) y =
      shellRealization g ω (x + y) := by
  apply congrArg g
  funext k
  apply ShellField.ext
  intro z
  simp only [ShellField.translateSequence_apply, ShellField.translate_apply]
  congr 1
  abel

private theorem average_eq_convolution (g : ShellSequence d → ℝ) (ψ : Vec d → ℝ)
    (ω : ShellSequence d) :
    shellRealization (shellKernelAverage ψ g) ω = fun x =>
      (ψ ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] (fun y => shellRealization g ω (-y))) (-x) := by
  funext x
  rw [convolution_def]
  change (∫ y, shellRealization g (ShellField.translateSequence x ω) y * ψ y) =
    ∫ y, ψ y * shellRealization g ω (-(-x - y))
  simp_rw [shellRealization_translate, neg_sub, sub_neg_eq_add, add_comm x, mul_comm (ψ _)]

private theorem locallyIntegrable_reflected_realization {g : ShellSequence d → ℝ}
    (hg : Measurable g) {B : ℝ} (hB : ∀ ω, ‖g ω‖ ≤ B) (ω : ShellSequence d) :
    LocallyIntegrable (fun y => shellRealization g ω (-y)) volume := by
  have hm : Measurable (fun y => shellRealization g ω (-y)) :=
    ((measurable_shellRealization hg).comp measurable_prodMk_left).comp
    (measurable_neg (G := Vec d))
  refine (locallyIntegrable_const (μ := volume) B).mono hm.stronglyMeasurable.aestronglyMeasurable
    (ae_of_all _ fun y => (hB _).trans (le_abs_self B))

/-- A smooth compactly supported kernel makes the realization smooth. -/
theorem contDiff_shellKernelAverage_realization {g : ShellSequence d → ℝ} (hg : Measurable g)
    {B : ℝ} (hB : ∀ ω, ‖g ω‖ ≤ B) {ψ : Vec d → ℝ} {n : ℕ∞} (hψ : ContDiff ℝ n ψ)
    (hc : HasCompactSupport ψ) (ω : ShellSequence d) :
    ContDiff ℝ n (shellRealization (shellKernelAverage ψ g) ω) := by
  rw [average_eq_convolution]
  exact (hc.contDiff_convolution_left (ContinuousLinearMap.mul ℝ ℝ) hψ
    (locallyIntegrable_reflected_realization hg hB ω)).comp contDiff_id.neg

/-- The spatial gradient of the smoothed realization is the realization of
the stationary gradient generator, evaluated on each coordinate vector. -/
theorem fderiv_shellKernelAverage_apply_basis {g : ShellSequence d → ℝ} (hg : Measurable g)
    {B : ℝ} (hB : ∀ ω, ‖g ω‖ ≤ B) {ψ : Vec d → ℝ} (hψ : ContDiff ℝ 1 ψ)
    (hc : HasCompactSupport ψ) (ω : ShellSequence d) (x : Vec d) (i : Fin d) :
    fderiv ℝ (shellRealization (shellKernelAverage ψ g) ω) x (basisVec i) =
      (shellRealization (shellSmoothedGradient g ψ) ω x).toVec i := by
  let L := ContinuousLinearMap.mul ℝ ℝ
  let f := fun y => shellRealization g ω (-y)
  have hfm : Measurable f := ((measurable_shellRealization hg).comp
    measurable_prodMk_left).comp measurable_neg
  have hf : LocallyIntegrable f volume := locallyIntegrable_reflected_realization hg hB ω
  have hd := (hc.hasFDerivAt_convolution_left L hψ hf (-x)).comp x (hasFDerivAt_id x).neg
  have he : Integrable (fun y => f (-x - y) • fderiv ℝ ψ y) := by
    apply ((hψ.continuous_fderiv one_ne_zero).integrable_of_hasCompactSupport (hc.fderiv ℝ)).norm
      |>.const_mul B |>.mono'
    · exact ((hfm.comp (measurable_const.sub measurable_id)).smul
        (hψ.continuous_fderiv one_ne_zero).measurable).stronglyMeasurable.aestronglyMeasurable
    · exact ae_of_all _ fun y => by
        rw [norm_smul]
        exact mul_le_mul_of_nonneg_right (hB _) (norm_nonneg _)
  rw [average_eq_convolution]
  change fderiv ℝ ((ψ ⋆[L, volume] f) ∘ Neg.neg) x (basisVec i) = _
  rw [hd.fderiv]
  simp only [ContinuousLinearMap.comp_apply, neg_apply, ContinuousLinearMap.id_apply,
    map_neg, convolution_def]
  have hL (y : Vec d) :
      L.precompL (Vec d) (fderiv ℝ ψ y) (f (-x - y)) = f (-x - y) • fderiv ℝ ψ y := by
    ext z
    simp only [precompL_apply, L, mul_apply', smul_apply, smul_eq_mul, mul_comm]
  simp_rw [hL]
  rw [ContinuousLinearMap.integral_apply he]
  let K := shellKernelGradient ψ
  have hK : Integrable K := (continuous_shellKernelGradient hψ).integrable_of_hasCompactSupport
    (hasCompactSupport_shellKernelGradient hc)
  let coord : HilbertVec d →L[ℝ] ℝ := (ContinuousLinearMap.proj i).comp
    (HilbertVec.continuousLinearEquivVec d).toContinuousLinearMap
  change _ = -(coord (∫ y, shellRealization g (ShellField.translateSequence x ω) y • K y))
  have heK : Integrable (fun y => shellRealization g (ShellField.translateSequence x ω) y • K y) := by
    apply (hK.norm.const_mul B).mono'
    · exact ((measurable_shellRealization hg).comp measurable_prodMk_left |>.smul
        (continuous_shellKernelGradient hψ).measurable).stronglyMeasurable.aestronglyMeasurable
    · exact ae_of_all _ fun y => by
        rw [norm_smul]
        exact mul_le_mul_of_nonneg_right (hB _) (norm_nonneg _)
  rw [← coord.integral_comp_comm heK]
  change -(∫ y, f (-x - y) * fderiv ℝ ψ y (basisVec i)) =
    -(∫ y, shellRealization g (ShellField.translateSequence x ω) y * fderiv ℝ ψ y (basisVec i))
  congr 1
  exact integral_congr_ae (ae_of_all _ fun y => by
    dsimp only [f]
    rw [shellRealization_translate, neg_sub, sub_neg_eq_add, add_comm y])

private theorem integral_shellKernelGradient (ω : ShellSequence d)
    {ψ : Vec d → ℝ} (hψ : ContDiff ℝ 1 ψ) (hc : HasCompactSupport ψ) :
    (∫ y, shellKernelGradient ψ y) = 0 := by
  let g : ShellSequence d → ℝ := fun _ => 1
  have hB (ω' : ShellSequence d) : ‖g ω'‖ ≤ 1 := by simp [g]
  have he : shellRealization (shellKernelAverage ψ g) ω = fun _ => ∫ y, ψ y := by
    funext x
    simp [shellRealization, shellKernelAverage, g]
  have hzero := fderiv_shellKernelAverage_apply_basis (g := g) measurable_const hB hψ hc ω 0
  have hderiv : fderiv ℝ (fun _ : Vec d => ∫ y, ψ y) 0 = 0 := by
    exact (hasFDerivAt_const (∫ y, ψ y) (0 : Vec d)).fderiv
  simp only [he, hderiv, zero_apply] at hzero
  apply (HilbertVec.continuousLinearEquivVec d).injective
  change (∫ y, shellKernelGradient ψ y).toVec = (0 : Vec d)
  funext i
  have hi := hzero i
  change 0 = (-(∫ y, (1 : ℝ) • shellKernelGradient ψ y)).toVec i at hi
  simp only [one_smul] at hi
  exact (neg_eq_zero.mp hi.symm)

/-- Each generator has zero stationary mean. -/
theorem integral_shellSmoothedGradient_eq_zero (hP : ShellLaw d gamma cstar P)
    {g : ShellSequence d → ℝ} (hg : Measurable g) {B : ℝ} (hB : ∀ ω, ‖g ω‖ ≤ B)
    {ψ : Vec d → ℝ} (hψ : ContDiff ℝ 1 ψ) (hc : HasCompactSupport ψ) :
    (∫ ω, shellSmoothedGradient g ψ ω ∂P.toMeasure) = 0 := by
  let K := shellKernelGradient ψ
  have hK := continuous_shellKernelGradient hψ
  have hKi : Integrable K := hK.integrable_of_hasCompactSupport (hasCompactSupport_shellKernelGradient hc)
  have hi : Integrable (fun p : Vec d × ShellSequence d => shellRealization g p.2 p.1 • K p.1)
      (volume.prod P.toMeasure) := by
    apply ((hKi.norm.const_mul B).comp_fst P.toMeasure).mono'
    · exact (((measurable_shellRealization hg).comp measurable_swap).smul
        (hK.measurable.comp measurable_fst)).stronglyMeasurable.aestronglyMeasurable
    · exact ae_of_all _ fun p => by
        rw [norm_smul]
        exact mul_le_mul_of_nonneg_right (hB _) (norm_nonneg _)
  simp only [shellSmoothedGradient, integral_neg, neg_eq_zero]
  change (∫ ω, ∫ y, shellRealization g ω y • K y ∂volume ∂P.toMeasure) = 0
  rw [← integral_integral_swap hi]
  have hmean (y : Vec d) : (∫ ω, shellRealization g ω y ∂P.toMeasure) =
      ∫ ω, g ω ∂P.toMeasure := by
    have hm := Ergodic.shellLaw_measurePreserving_translate hP y
    change (∫ ω, g (ShellField.translateSequence y ω) ∂P.toMeasure) = _
    rw [← integral_map hm.measurable.aemeasurable hg.stronglyMeasurable.aestronglyMeasurable, hm.map_eq]
  simp_rw [integral_smul_const, hmean]
  rw [integral_smul]
  obtain ⟨ω⟩ : Nonempty (ShellSequence d) := nonempty_of_isProbabilityMeasure P.toMeasure
  rw [integral_shellKernelGradient ω hψ hc, smul_zero]

end SpontaneousStochasticity.Grad
