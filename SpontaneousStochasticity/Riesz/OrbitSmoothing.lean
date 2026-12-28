module

public import SpontaneousStochasticity.TranslationSpectral.StrongContinuity
public import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.ContDiff.Convolution

/-! # Smoothing the stationary orbit in L²

Differentiating a compactly smoothed orbit differentiates the reflected
kernel. When the observable already has a strong derivative, convolution
commutes with that derivative.
-/

public section

namespace SpontaneousStochasticity.Riesz

open MeasureTheory Homogenization TranslationSpectral Filter
open scoped ENNReal Convolution Topology

variable {d : ℕ} {gamma cstar : ℝ} {P : ProbabilityMeasure (ShellSequence d)}

private theorem integrable_shellOrbit_smul_real (hP : ShellLaw d gamma cstar P)
    {ψ : Vec d → ℝ} (hψ : Integrable ψ) (f : Lp ℂ 2 P.toMeasure) :
    Integrable (fun x => ψ x • shellTranslation hP x f) :=
  hψ.smul_bdd ‖f‖ (continuous_shellTranslation hP f).aestronglyMeasurable
    (ae_of_all _ fun _x => (LinearIsometryEquiv.norm_map _ _).le)

/-- Smoothing by an integrable spatial kernel as a bounded operator on
stationary L². -/
@[expose] noncomputable def rieszOrbitAverage (hP : ShellLaw d gamma cstar P)
    (ψ : Vec d → ℝ) (hψ : Integrable ψ) : Lp ℂ 2 P.toMeasure →L[ℝ] Lp ℂ 2 P.toMeasure :=
  LinearMap.mkContinuous
    { toFun := fun f => ∫ x, ψ x • shellTranslation hP x f
      map_add' := fun f g => by
        simpa only [map_add, smul_add] using
          integral_add (integrable_shellOrbit_smul_real hP hψ f) (integrable_shellOrbit_smul_real hP hψ g)
      map_smul' := fun c f => by
        change (∫ x, ψ x • shellTranslation hP x (c • f)) =
          c • ∫ x, ψ x • shellTranslation hP x f
        rw [← integral_smul]
        exact integral_congr_ae (ae_of_all _ fun x => by
          change ψ x • shellTranslation hP x (c • f) = c • ψ x • shellTranslation hP x f
          rw [map_real_smul, smul_comm (ψ x) c]
          exact (shellTranslation hP x).continuous) }
    (∫ x, ‖ψ x‖) (fun f => by
      refine (norm_integral_le_integral_norm _).trans_eq ?_
      simp only [norm_smul, LinearIsometryEquiv.norm_map, integral_mul_const])

theorem rieszOrbitAverage_apply (hP : ShellLaw d gamma cstar P)
    (ψ : Vec d → ℝ) (hψ : Integrable ψ) (f : Lp ℂ 2 P.toMeasure) :
    rieszOrbitAverage hP ψ hψ f = ∫ x, ψ x • shellTranslation hP x f := rfl

private theorem shellTranslation_rieszOrbitAverage (hP : ShellLaw d gamma cstar P)
    {ψ : Vec d → ℝ} (hψ : Integrable ψ) (f : Lp ℂ 2 P.toMeasure) (y : Vec d) :
    shellTranslation hP y (rieszOrbitAverage hP ψ hψ f) =
      ∫ x, ψ x • shellTranslation hP (x + y) f := by
  let L : Lp ℂ 2 P.toMeasure →L[ℝ] Lp ℂ 2 P.toMeasure :=
    (shellTranslation hP y).toContinuousLinearEquiv.toContinuousLinearMap.restrictScalars ℝ
  rw [rieszOrbitAverage_apply]
  change L (∫ x, ψ x • shellTranslation hP x f) = _
  rw [← L.integral_comp_comm (integrable_shellOrbit_smul_real hP hψ f)]
  apply integral_congr_ae
  refine ae_of_all _ fun x => ?_
  change L (ψ x • shellTranslation hP x f) = _
  rw [map_smul]
  change ψ x • shellTranslation hP y (shellTranslation hP x f) = _
  rw [← shellTranslation_add, add_comm y x]

/-- The kernel for the directional derivative at zero of the smoothed orbit. -/
@[expose] noncomputable def rieszDerivativeKernel (ψ : Vec d → ℝ) (e : Vec d) (x : Vec d) : ℝ :=
  -fderiv ℝ ψ x e

theorem integrable_rieszDerivativeKernel (ψ : Vec d → ℝ) (e : Vec d)
    (hc : ContDiff ℝ 1 ψ) (hs : HasCompactSupport ψ) :
    Integrable (rieszDerivativeKernel ψ e) := by
  apply Continuous.integrable_of_hasCompactSupport
  · exact ((ContinuousLinearMap.apply ℝ ℝ e).continuous.comp
      (hc.continuous_fderiv one_ne_zero)).neg
  · exact (hs.fderiv (𝕜 := ℝ)).mono (fun x hx hz => hx (by simp [rieszDerivativeKernel, hz]))

/-- Differentiating a spatial convolution differentiates the kernel with the
sign dictated by positive shifts. -/
theorem hasDerivAt_rieszOrbitAverage (hP : ShellLaw d gamma cstar P)
    (f : Lp ℂ 2 P.toMeasure) (ψ : Vec d → ℝ) (hc : ContDiff ℝ 1 ψ)
    (hs : HasCompactSupport ψ) (e : Vec d) :
    HasDerivAt (fun t : ℝ => shellTranslation hP (t • e)
        (rieszOrbitAverage hP ψ (hc.continuous.integrable_of_hasCompactSupport hs) f))
      (rieszOrbitAverage hP (rieszDerivativeKernel ψ e) (integrable_rieszDerivativeKernel ψ e hc hs) f) 0 := by
  let L := (ContinuousLinearMap.lsmul (E := Lp ℂ 2 P.toMeasure) ℝ ℝ).flip
  let p (x : Vec d) := ψ (-x)
  have hc' : ContDiff ℝ 1 p := hc.comp contDiff_neg
  have hs' : HasCompactSupport p := hs.comp_homeomorph (Homeomorph.neg _)
  let W (x : Vec d) := shellTranslation hP x f
  have hW : LocallyIntegrable W volume := (continuous_shellTranslation hP f).locallyIntegrable
  have hconv := hs'.hasFDerivAt_convolution_right L hW hc' (0 : Vec d)
  have hh (t : ℝ) : HasDerivAt (fun t : ℝ => t • e) e t := by
    have h := (hasDerivAt_id t).smul_const e
    simpa only [one_smul, id_eq] using! h
  have hkernel (x : Vec d) : (fderiv ℝ p (-x)) e = rieszDerivativeKernel ψ e x := by
    let N := -ContinuousLinearMap.id ℝ (Vec d)
    have hψ' : HasFDerivAt ψ (fderiv ℝ ψ x) (N (-x)) := by
      change HasFDerivAt ψ (fderiv ℝ ψ x) (-(-x))
      rw [neg_neg]
      exact (hc.differentiable one_ne_zero x).hasFDerivAt
    have h' : HasFDerivAt p ((fderiv ℝ ψ x).comp N) (-x) :=
      hψ'.comp (-x) N.hasFDerivAt
    rw [h'.fderiv]
    simp [rieszDerivativeKernel, N]
  have hvalue : ((W ⋆[L.precompR (Vec d), volume] fderiv ℝ p) 0) e =
      rieszOrbitAverage hP (rieszDerivativeKernel ψ e) (integrable_rieszDerivativeKernel ψ e hc hs) f := by
    rw [convolution_precompR_apply L hW (hs'.fderiv ℝ) (hc'.continuous_fderiv one_ne_zero),
      rieszOrbitAverage_apply]
    change (∫ x, (fderiv ℝ p (0 - x)) e • W x) = _
    simp only [zero_sub, hkernel, W]
  have hfun (t : ℝ) :
      (W ⋆[L, volume] p) (t • e) = shellTranslation hP (t • e)
        (rieszOrbitAverage hP ψ (hc.continuous.integrable_of_hasCompactSupport hs) f) := by
    rw [shellTranslation_rieszOrbitAverage]
    change (∫ x, ψ (-(t • e - x)) • shellTranslation hP x f) = _
    simp only [neg_sub]
    rw [← integral_add_right_eq_self (fun x => ψ (x - t • e) • shellTranslation hP x f) (t • e)]
    simp only [add_sub_cancel_right]
  -- The convolution derivative evaluates the kernel derivative at the direction e.
  have hconv' : HasFDerivAt (W ⋆[L, volume] p)
      ((W ⋆[L.precompR (Vec d), volume] fderiv ℝ p) 0) ((0 : ℝ) • e) := by
    simpa only [zero_smul] using hconv
  have hd' := hconv'.comp_hasDerivAt 0 (hh 0)
  rw [hvalue] at hd'
  simpa only [Function.comp_def, hfun] using hd'

/-- Convolution commutes with an existing directional derivative. -/
theorem hasDerivAt_rieszOrbitAverage_of_hasDerivAt (hP : ShellLaw d gamma cstar P)
    (f f' : Lp ℂ 2 P.toMeasure) (ψ : Vec d → ℝ) (hψ : Integrable ψ) (e : Vec d)
    (hf : HasDerivAt (fun t : ℝ => shellTranslation hP (t • e) f) f' 0) :
    HasDerivAt (fun t : ℝ => shellTranslation hP (t • e) (rieszOrbitAverage hP ψ hψ f))
      (rieszOrbitAverage hP ψ hψ f') 0 := by
  let L := rieszOrbitAverage hP ψ hψ
  have hcomm (t : ℝ) : shellTranslation hP (t • e) (L f) = L (shellTranslation hP (t • e) f) := by
    rw [shellTranslation_rieszOrbitAverage hP hψ]
    change _ = rieszOrbitAverage hP ψ hψ _
    simp only [rieszOrbitAverage_apply, shellTranslation_add]
  have hh : HasDerivAt (fun t : ℝ => L (shellTranslation hP (t • e) f)) (L f') 0 :=
    L.hasFDerivAt.comp_hasDerivAt 0 hf
  simpa only [← hcomm] using hh

end SpontaneousStochasticity.Riesz
