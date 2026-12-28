module

public import SpontaneousStochasticity.Riesz.OrbitSmoothing
public import SpontaneousStochasticity.Riesz.HorizontalCoordinates
public import SpontaneousStochasticity.Grad.PotentialSpace
import SpontaneousStochasticity.Riesz.RegularizedConvolution
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-! # The bounded stationary gradient generators in L² -/

public section

namespace SpontaneousStochasticity.Riesz

open MeasureTheory Homogenization TranslationSpectral Grad
  Algsuperdiff.Probability.Stationary
open scoped ENNReal

variable {d : ℕ} {gamma cstar : ℝ} {P : ProbabilityMeasure (ShellSequence d)}

private theorem ae_rieszOrbitAverage (hP : ShellLaw d gamma cstar P)
    (κ : Vec d → ℝ) (hκ : Integrable κ) (f : Lp ℂ 2 P.toMeasure) :
    (rieszOrbitAverage hP κ hκ f : ShellSequence d → ℂ) =ᵐ[P.toMeasure]
      fun ω => ∫ x, (κ x : ℂ) * shellRealization f ω x := by
  let e : EuclideanSpace ℝ (Fin d) ≃ᵐ Vec d := (MeasurableEquiv.toLp 2 (Vec d)).symm
  have he : MeasurePreserving e volume volume := PiLp.volume_preserving_ofLp (Fin d)
  let φ : EuclideanSpace ℝ (Fin d) → ℂ := fun x => (κ (e x) : ℂ)
  have hφ : Integrable φ := he.integrable_comp_of_integrable (Complex.ofRealCLM.integrable_comp hκ)
  have hBochner : rieszOrbitAverage hP κ hκ f =
      ∫ x, φ x • shellEuclideanTranslation hP x f := by
    rw [rieszOrbitAverage_apply, ← he.integral_comp' (fun x => κ x • shellTranslation hP x f)]
    apply integral_congr_ae
    refine ae_of_all _ fun x => ?_
    exact RCLike.real_smul_eq_coe_smul (K := ℂ) _ _
  rw [hBochner]
  refine (ae_integral_shellEuclideanTranslation hP f hφ).trans (ae_of_all _ fun ω => ?_)
  exact he.integral_comp' (fun x => (κ x : ℂ) * shellRealization f ω x)

/-- The derivative-kernel averages of a real scalar observable, assembled in
the real vector carrier. -/
noncomputable def rieszSmoothedVector (hP : ShellLaw d gamma cstar P)
    (ψ : Vec d → ℝ) (hc : ContDiff ℝ 1 ψ) (hs : HasCompactSupport ψ) :
    ScalarL2 P.toMeasure →L[ℝ] VectorL2 d P.toMeasure :=
  rieszRealVector.comp (ContinuousLinearMap.pi fun i : Fin d =>
    (rieszOrbitAverage hP (rieszDerivativeKernel ψ (basisVec i))
      (integrable_rieszDerivativeKernel ψ (basisVec i) hc hs)).comp
      (Complex.ofRealCLM.compLpL 2 P.toMeasure))

theorem rieszSmoothedVector_apply (hP : ShellLaw d gamma cstar P)
    (ψ : Vec d → ℝ) (hc : ContDiff ℝ 1 ψ) (hs : HasCompactSupport ψ)
    (g : ScalarL2 P.toMeasure) :
    rieszSmoothedVector hP ψ hc hs g =
      rieszRealVector (fun i : Fin d => rieszOrbitAverage hP (rieszDerivativeKernel ψ (basisVec i))
        (integrable_rieszDerivativeKernel ψ (basisVec i) hc hs)
        (Complex.ofRealCLM.compLpL 2 P.toMeasure g)) := by
  unfold rieszSmoothedVector
  rw [ContinuousLinearMap.comp_apply]
  congr 1

/-- The derivative-kernel averages are precisely the generator of the paper
on bounded measurable representatives. -/
theorem ae_rieszSmoothedVector (hP : ShellLaw d gamma cstar P)
    (ψ : Vec d → ℝ) (hc : ContDiff ℝ 1 ψ) (hs : HasCompactSupport ψ)
    (g : ScalarL2 P.toMeasure) {g₀ : ShellSequence d → ℝ}
    (hg : (g : ShellSequence d → ℝ) =ᵐ[P.toMeasure] g₀)
    (hm : Measurable g₀) {B : ℝ} (hB : ∀ ω, ‖g₀ ω‖ ≤ B) :
    (rieszSmoothedVector hP ψ hc hs g : ShellSequence d → HilbertVec d) =ᵐ[P.toMeasure]
      shellSmoothedGradient g₀ ψ := by
  let f := Complex.ofRealCLM.compLpL 2 P.toMeasure g
  let κ (i : Fin d) := rieszDerivativeKernel ψ (basisVec i)
  let hκ (i : Fin d) := integrable_rieszDerivativeKernel ψ (basisVec i) hc hs
  let v (i : Fin d) := rieszOrbitAverage hP (κ i) (hκ i) f
  have hf : (f : ShellSequence d → ℂ) =ᵐ[P.toMeasure] fun ω => (g₀ ω : ℂ) :=
    (Complex.ofRealCLM.coeFn_compLpL g).trans (hg.fun_comp Complex.ofRealCLM)
  have hrepr (i : Fin d) := ae_rieszOrbitAverage hP (κ i) (hκ i) f
  rw [rieszSmoothedVector_apply]
  change (rieszRealVector v : ShellSequence d → HilbertVec d) =ᵐ[P.toMeasure] _
  filter_upwards [ae_rieszRealVector v, ae_all_iff.2 hrepr,
    ae_ae_shellRealization_congr hP hf] with ω h₁ h₂ h₃
  rw [h₁]
  apply PiLp.ext
  intro i
  have hpoint : (∫ x, (κ i x : ℂ) * shellRealization f ω x) =
      ((∫ x, κ i x * shellRealization g₀ ω x : ℝ) : ℂ) := by
    rw [← integral_complex_ofReal]
    exact integral_congr_ae (h₃.mono fun x hx => by
      change (κ i x : ℂ) * shellRealization f ω x = _
      rw [hx]
      exact (Complex.ofReal_mul (κ i x) (shellRealization g₀ ω x)).symm)
  have hK := continuous_shellKernelGradient hc
  have hKi : Integrable (shellKernelGradient ψ) :=
    hK.integrable_of_hasCompactSupport (hasCompactSupport_shellKernelGradient hs)
  have hI : Integrable (fun x => shellRealization g₀ ω x • shellKernelGradient ψ x) :=
    hKi.bdd_smul B ((measurable_shellRealization hm).comp (measurable_const.prodMk
      measurable_id)).aestronglyMeasurable (ae_of_all _ fun x => hB _)
  let L : HilbertVec d →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin d => ℝ) i
  change (v i ω).re = L (-∫ x, shellRealization g₀ ω x • shellKernelGradient ψ x)
  rw [h₂, hpoint, Complex.ofReal_re, map_neg, ← L.integral_comp_comm hI, ← integral_neg]
  apply integral_congr_ae
  refine ae_of_all _ fun x => ?_
  dsimp only
  rw [map_smul]
  change -fderiv ℝ ψ x (basisVec i) * shellRealization g₀ ω x =
    -(shellRealization g₀ ω x * fderiv ℝ ψ x (basisVec i))
  rw [neg_mul, mul_comm (fderiv ℝ ψ x (basisVec i))]

/-- Each smoothed vector has a strong horizontal scalar potential. -/
theorem rieszSmoothedVector_mem_horizontalGradientRange (hP : ShellLaw d gamma cstar P)
    [VAddInvariantMeasure (Vec d) (ShellSequence d) P.toMeasure]
    (ψ : Vec d → ℝ) (hc : ContDiff ℝ 1 ψ) (hs : HasCompactSupport ψ)
    (g : ScalarL2 P.toMeasure) :
    rieszSmoothedVector hP ψ hc hs g ∈ horizontalGradientRange (μ := P.toMeasure) := by
  let f := Complex.ofRealCLM.compLpL 2 P.toMeasure g
  let G := rieszOrbitAverage hP ψ (hc.continuous.integrable_of_hasCompactSupport hs) f
  refine ⟨Complex.reCLM.compLpL 2 P.toMeasure G, ?_⟩
  rw [rieszSmoothedVector_apply]
  apply hasHorizontalGradient_rieszRealVector hP
  intro i
  exact hasDerivAt_rieszOrbitAverage hP f ψ hc hs (basisVec i)

end SpontaneousStochasticity.Riesz
