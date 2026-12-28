module

public import SpontaneousStochasticity.BlockExpansion.Interfaces.Expansion
import SpontaneousStochasticity.Deductions.Mollified.Spatial
import SpontaneousStochasticity.Statements.Defs.TriadicCube
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import SpontaneousStochasticity.Grad.FluxDuality
import SpontaneousStochasticity.Gain.PotentialOperator
import SpontaneousStochasticity.Grad.StationaryExistence
import SpontaneousStochasticity.BlockExpansion.Smoothed.Top
import SpontaneousStochasticity.BlockExpansion.Smoothed.Smooth
import SpontaneousStochasticity.Energy.KernelSupport

/-! # Weak divergence and projection of the mollified actual flux -/

public section

namespace SpontaneousStochasticity.Deductions.Mollified

open MeasureTheory Homogenization Grad BlockExpansion BlockExpansion.Smoothed
open Algsuperdiff.Frozen.Assumptions Compare Radial
open scoped ENNReal InnerProductSpace

variable {d : ℕ} {γ cstar : ℝ} {P : ProbabilityMeasure (ShellSequence d)}

private theorem gradient_neg (ψ : Vec d → ℝ)
    (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) (x : Vec d) :
    shellKernelGradient (ψ ∘ Neg.neg) x = -shellKernelGradient ψ (-x) := by
  have hd := ((hψ.differentiable (by simp) (-x)).hasFDerivAt).comp x (hasFDerivAt_id x).neg
  apply HilbertVec.ext
  intro i
  change fderiv ℝ (ψ ∘ Neg.neg) x (basisVec i) = -(fderiv ℝ ψ (-x) (basisVec i))
  rw [hd.fderiv]
  simp only [ContinuousLinearMap.comp_apply, neg_apply,
    ContinuousLinearMap.id_apply, map_neg]

/-- Every square-integrable stationary flux whose spatial realizations
annihilate compact gradients has zero potential projection. -/
theorem projection_zero_of_divergence (hP : ShellLaw d γ cstar P)
    {Φ : ShellSequence d → HilbertVec d} (hΦ : Measurable Φ)
    (h₂ : MemLp Φ 2 P.toMeasure)
    (hdiv : ∀ᵐ ω ∂P.toMeasure, ∀ ψ : Vec d → ℝ, ContDiff ℝ (⊤ : ℕ∞) ψ →
      HasCompactSupport ψ → (∫ x, ⟪shellRealization Φ ω x, shellKernelGradient ψ x⟫_ℝ) = 0) :
    comparisonProjection P (h₂.toLp Φ) = 0 := by
  let J := h₂.toLp Φ
  have ht := Gain.comparison_projection_eq_zero_iff_tests J
  have hz : (Gain.comparisonPot P).orthogonalProjectionOnto J = 0 := by
    apply ht.mpr
    intro g hg ⟨B,hb⟩ ψ hψ hc
    have hpair : (fun ω => ⟪J ω, shellSmoothedGradient g ψ ω⟫_ℝ) =ᵐ[P.toMeasure]
        (fun ω => ⟪Φ ω, shellSmoothedGradient g ψ ω⟫_ℝ) :=
      h₂.coeFn_toLp.mono fun ω hw => congrArg (fun v => ⟪v, shellSmoothedGradient g ψ ω⟫_ℝ) hw
    rw [integral_congr_ae hpair,
      integral_inner_shellSmoothedGradient hP hΦ (h₂.integrable (by norm_num)) hg hb
        (hψ.of_le (by simp)) hc, neg_eq_zero]
    apply integral_eq_zero_of_ae
    filter_upwards [hdiv] with ω hw
    let η := ψ ∘ (Neg.neg : Vec d → Vec d)
    have hη : ContDiff ℝ (⊤ : ℕ∞) η := hψ.comp contDiff_id.neg
    have hcη : HasCompactSupport η := hc.comp_homeomorph (Homeomorph.neg (Vec d))
    have hchange := (Measure.measurePreserving_neg (volume : Measure (Vec d))).integral_comp
      measurableEmbedding_neg (fun x => ⟪shellRealization Φ ω x, shellKernelGradient η x⟫_ℝ)
    have hzero : (∫ y, ⟪shellRealization Φ ω (-y), shellKernelGradient ψ y⟫_ℝ) = 0 := by
      have hh := hchange.trans (hw η hη hcη)
      simpa only [η, gradient_neg ψ hψ, neg_neg, inner_neg_right, integral_neg,
        neg_eq_zero] using hh
    exact mul_eq_zero_of_right _ hzero
  change ((Gain.comparisonPot P).orthogonalProjectionOnto J : ShellGradientL2 P) = 0
  rw [hz]
  rfl

/-- The origin value of the mollified flux, before any normalization. -/
@[expose] noncomputable def mollifiedFlux (hP : ShellLaw d γ cstar P)
    (ν : Set.Ioi (0 : ℝ)) (r m : ℤ) (adj : Bool) (e : Vec d)
    (ζ : Vec d → ℝ) (ω : ShellSequence d) : HilbertVec d :=
  smooth ζ m (fun x => matVecMul (coeff ν r adj ω x) (gradient hP ν r adj e ω x)) 0

private noncomputable def actualFlux (hP : ShellLaw d γ cstar P)
    (ν : Set.Ioi (0 : ℝ)) (r : ℤ) (adj : Bool) (e : Vec d) :
    ShellSequence d → HilbertVec d :=
  shellSkewFlux ν.1 (signedSkew r adj)
    (fun ω => HilbertVec.ofVec e + correction hP ν r adj e ω)

private theorem actual_flux_realization (hP : ShellLaw d γ cstar P)
    (ν : Set.Ioi (0 : ℝ)) (r : ℤ) (adj : Bool) (e : Vec d)
    (ω : ShellSequence d) (x : Vec d) :
    shellRealization (actualFlux hP ν r adj e) ω x =
      HilbertVec.ofVec (matVecMul (coeff ν r adj ω x) (gradient hP ν r adj e ω x)) := by
  rw [← HilbertVec.ofVec_toVec (shellRealization (actualFlux hP ν r adj e) ω x)]
  unfold shellRealization actualFlux
  rw [shellSkewFlux_toVec, (signed_field hP r adj).2.2.2.1, zero_add]
  rfl

private theorem measurable_actual_flux (hP : ShellLaw d γ cstar P)
    (ν : Set.Ioi (0 : ℝ)) (r : ℤ) (adj : Bool) (e : Vec d) :
    Measurable (actualFlux hP ν r adj e) :=
  (stronglyMeasurable_shellSkewFlux (m := ⟨MeasurableSpace.pi, le_rfl⟩) ν.1
    (stronglyMeasurable_shellSkewOperator (signed_field hP r adj))
    (stronglyMeasurable_const.add (Lp.stronglyMeasurable _))).measurable

private theorem locallyIntegrable_actual_flux (hP : ShellLaw d γ cstar P)
    (ν : Set.Ioi (0 : ℝ)) (r : ℤ) (adj : Bool) (e : Vec d) :
    ∀ᵐ ω ∂P.toMeasure, LocallyIntegrable (shellRealization (actualFlux hP ν r adj e) ω) volume := by
  let F : ShellGradientL2 P := correction hP ν r adj e
  let G (ω : ShellSequence d) := HilbertVec.ofVec e + F ω
  have hG : Measurable G := measurable_const.add (Lp.stronglyMeasurable F).measurable
  have hG₂ : MemLp G 2 P.toMeasure := (memLp_const (HilbertVec.ofVec e)).add (Lp.memLp F)
  have hlocal : ∀ᵐ ω ∂P.toMeasure, ∀ M : ℕ+,
      MemLp (shellRealization (actualFlux hP ν r adj e) ω) 2
        (volumeMeasureOn (triadicCube d M)) := by
    unfold actualFlux
    exact ae_memLp_two_shellSkewFlux hP (signed_field hP r adj) ν.1 hG hG₂
  exact hlocal.mono fun ω hw => locallyIntegrable_of_triadic
    (f := shellRealization (actualFlux hP ν r adj e) ω) hw

private theorem actual_flux_divergence (stat : stationaryGradientsStmt)
    (hP : ShellLaw d γ cstar P) (ν : Set.Ioi (0 : ℝ)) (r : ℤ) (adj : Bool) (e : Vec d) :
    ∀ᵐ ω ∂P.toMeasure, ∀ ψ : Vec d → ℝ, ContDiff ℝ (⊤ : ℕ∞) ψ →
      HasCompactSupport ψ → (∫ x, ⟪shellRealization (actualFlux hP ν r adj e) ω x,
        shellKernelGradient ψ x⟫_ℝ) = 0 := by
  have hF := ((stat d γ cstar P hP r ν adj).2 e).1
  filter_upwards [ae_stationary_gradient_flux_divergence_free hP (signed_field hP r adj) ν.1
    e (correction hP ν r adj e) hF] with ω hdiv
  intro ψ hψ hc
  obtain ⟨M, hM⟩ := compact_subset_triadic hc
  rw [integral_gradient_eq_restrict _ hM]
  simpa only [actualFlux, HilbertVec.inner_def, shellKernelGradient, HilbertVec.toVec_ofVec] using
    hdiv M ψ hψ hc hM

private theorem mollifiedFlux_eq (hP : ShellLaw d γ cstar P)
    (ν : Set.Ioi (0 : ℝ)) (r m : ℤ) (adj : Bool) (e : Vec d)
    {ζ : Vec d → ℝ} (hζ : IsKernel ζ) (ω : ShellSequence d) :
    mollifiedFlux hP ν r m adj e ζ ω =
      ∫ y, radialMollifier ζ m (-y) • shellRealization (actualFlux hP ν r adj e) ω y := by
  simp only [mollifiedFlux, at_zero hζ, actual_flux_realization hP]

theorem measurable_mollifiedFlux (hP : ShellLaw d γ cstar P)
    (ν : Set.Ioi (0 : ℝ)) (r m : ℤ) (adj : Bool) (e : Vec d)
    {ζ : Vec d → ℝ} (hζ : IsKernel ζ) :
    Measurable (mollifiedFlux hP ν r m adj e ζ) := by
  simp only [funext (mollifiedFlux_eq hP ν r m adj e hζ)]
  have hk := (Energy.block_mollifier_origin_support m hζ.1 hζ.2.1 hζ.2.2.2.2.1).1.continuous
  exact (((hk.measurable.comp measurable_snd).smul
    (measurable_shellRealization (measurable_actual_flux hP ν r adj e)))
    |>.stronglyMeasurable.integral_prod_right').measurable

private theorem mollifiedFlux_shift (hP : ShellLaw d γ cstar P)
    (ν : Set.Ioi (0 : ℝ)) (r m : ℤ) (adj : Bool) (e : Vec d)
    {ζ : Vec d → ℝ} (hζ : IsKernel ζ) (ω : ShellSequence d) (x : Vec d) :
    shellRealization (mollifiedFlux hP ν r m adj e ζ) ω x =
      ∫ y, radialMollifier ζ m (-y) • shellRealization (actualFlux hP ν r adj e) ω (x+y) := by
  unfold shellRealization
  rw [mollifiedFlux_eq hP ν r m adj e hζ]
  simp only [shellRealization, comparison_translate_add, add_comm x]

private theorem ae_stationary_convolution_divergence
    {Φ Ψ : ShellSequence d → HilbertVec d} (hΦ : Measurable Φ)
    {k : Vec d → ℝ} (hk : Continuous k) (hkc : HasCompactSupport k)
    (hlocal : ∀ᵐ ω ∂P.toMeasure, LocallyIntegrable (shellRealization Φ ω) volume)
    (hdiv : ∀ᵐ ω ∂P.toMeasure, ∀ ψ : Vec d → ℝ, ContDiff ℝ (⊤ : ℕ∞) ψ →
      HasCompactSupport ψ → (∫ x, ⟪shellRealization Φ ω x, shellKernelGradient ψ x⟫_ℝ) = 0)
    (hshift : ∀ ω x, shellRealization Ψ ω x = ∫ y, k y • shellRealization Φ ω (x+y)) :
    ∀ᵐ ω ∂P.toMeasure, ∀ ψ : Vec d → ℝ, ContDiff ℝ (⊤ : ℕ∞) ψ →
      HasCompactSupport ψ → (∫ x, ⟪shellRealization Ψ ω x, shellKernelGradient ψ x⟫_ℝ) = 0 := by
  filter_upwards [hlocal, hdiv] with ω hi htest
  intro ψ hψ hc
  have hf : Measurable (shellRealization Φ ω) :=
    (measurable_shellRealization hΦ).comp measurable_prodMk_left
  have hz := convolution_divergence hf hi htest hk hkc hψ hc
  exact (integral_congr_ae (ae_of_all _ fun x =>
    congrArg (fun v => ⟪v, shellKernelGradient ψ x⟫_ℝ) (hshift ω x))).trans hz

/-- On one full-measure event, the convolution of the actual flux at
cutoff r annihilates every compact gradient, at any fixed smoothing scale. -/
theorem mollifiedFlux_divergence (stat : stationaryGradientsStmt)
    (hP : ShellLaw d γ cstar P) (ν : Set.Ioi (0 : ℝ)) (r m : ℤ) (adj : Bool) (e : Vec d)
    {ζ : Vec d → ℝ} (hζ : IsKernel ζ) :
    ∀ᵐ ω ∂P.toMeasure, ∀ ψ : Vec d → ℝ, ContDiff ℝ (⊤ : ℕ∞) ψ →
      HasCompactSupport ψ → (∫ x, ⟪shellRealization (mollifiedFlux hP ν r m adj e ζ) ω x,
        shellKernelGradient ψ x⟫_ℝ) = 0 := by
  obtain ⟨hk, hkc, _⟩ := Energy.block_mollifier_origin_support m hζ.1 hζ.2.1 hζ.2.2.2.2.1
  exact ae_stationary_convolution_divergence (Φ := actualFlux hP ν r adj e)
    (Ψ := mollifiedFlux hP ν r m adj e ζ) (k := fun y => radialMollifier ζ m (-y))
    (measurable_actual_flux hP ν r adj e) hk.continuous hkc
    (locallyIntegrable_actual_flux hP ν r adj e) (actual_flux_divergence stat hP ν r adj e)
    (mollifiedFlux_shift hP ν r m adj e hζ)

end SpontaneousStochasticity.Deductions.Mollified
