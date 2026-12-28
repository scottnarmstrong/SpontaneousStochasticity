module

public import SpontaneousStochasticity.Statements.Defs.Yaglom.H1Pair
public import Homogenization.Sobolev.WeakDerivatives
import SpontaneousStochasticity.Yaglom.Translation.WeakConvolution
import SpontaneousStochasticity.Domain.Close.BesselMollification
import SpontaneousStochasticity.Domain.Close.MollifiedTests
public import SpontaneousStochasticity.Endpoint.Mollifier
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-! Simultaneous mollification of a weak H¹ pair. -/

public section

namespace SpontaneousStochasticity.Yaglom

open Domain Endpoint Filter Function Homogenization MeasureTheory Set TemperedDistribution
open scoped Convolution ENNReal Topology

variable {d : ℕ}

private theorem physicalKernel_smooth (n : ℕ) :
    ContDiff ℝ (⊤ : ℕ∞) (fun x : Vec d => dyadicMollifier n (WithLp.toLp 2 x : EVec d)) :=
  (dyadicMollifier_contDiff n).comp
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d => ℝ)).symm.contDiff

private theorem physicalKernel_compact (n : ℕ) : HasCompactSupport (fun x : Vec d => dyadicMollifier n (WithLp.toLp 2 x : EVec d)) :=
  (hasCompactSupport_dyadicMollifier (d := d) n).comp_homeomorph
    (PiLp.continuousLinearEquiv 2 ℝ _).symm.toHomeomorph

/-- Smoothing a physical real representative with the dyadic compact kernel. -/
@[expose] noncomputable def yaglomMollify (n : ℕ) (f : Vec d → ℝ) : Vec d → ℝ :=
  f ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] fun x =>
    dyadicMollifier n (WithLp.toLp 2 x : EVec d)

private theorem yaglomMollify_eq (n : ℕ) (f : Vec d → ℝ) (x : Vec d) :
    yaglomMollify n f x = dyadicSmooth n (fun z : EVec d => f (WithLp.ofLp z)) (WithLp.toLp 2 x) := by
  have hm : (ContinuousLinearMap.mul ℝ ℝ).flip = (ContinuousLinearMap.mul ℝ ℝ) := by
    apply ContinuousLinearMap.ext
    intro a
    apply ContinuousLinearMap.ext
    intro b
    exact mul_comm b a
  rw [yaglomMollify, convolution_symm _ hm]
  simp only [dyadicSmooth, convolution_def, ContinuousLinearMap.mul_apply',
    ContinuousLinearMap.lsmul_apply, smul_eq_mul]
  let e := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d => ℝ)).toHomeomorph.toMeasurableEquiv
  have he : MeasurePreserving e volume volume := PiLp.volume_preserving_ofLp (Fin d)
  rw [← he.integral_comp' (fun y : Vec d =>
    dyadicMollifier n (WithLp.toLp 2 y : EVec d) * f (x - y))]
  rfl

/-- Whole-space mollification of a scalar L² class, with strong convergence. -/
theorem exists_yaglomMollifyLp {m : Measure (Vec d)} (hm : m = volume) (f : Lp ℝ 2 m) :
    ∃ S : ℕ → Lp ℝ 2 m, Tendsto S atTop (𝓝 f) ∧
      ∀ n, ⇑(S n) =ᵐ[volume] yaglomMollify n (⇑f) := by
  let E := EVec d
  let L := Lp ℂ 2 (volume : Measure E)
  have ofMP : MeasurePreserving (fun x : E => WithLp.ofLp x) volume m := by
    simpa only [hm] using PiLp.volume_preserving_ofLp (Fin d)
  have toMP : MeasurePreserving (fun x : Vec d => (WithLp.toLp 2 x : E)) m volume := by
    simpa only [hm] using PiLp.volume_preserving_toLp (Fin d)
  let fe := Lp.compMeasurePreserving _ ofMP f
  let v : L := Complex.ofRealCLM.compLpL 2 volume fe
  have hv : ⇑v =ᵐ[volume] fun x : E => Complex.ofReal (f (WithLp.ofLp x)) := by
    filter_upwards [Complex.ofRealCLM.coeFn_compLpL (p := 2) (μ := (volume : Measure E)) fe,
      Lp.coeFn_compMeasurePreserving f ofMP] with x h₁ h₂
    exact h₁.trans (congrArg Complex.ofReal h₂)
  have hzero : besselPotential E ℂ 0 (Lp.toTemperedDistribution v) =
      Lp.toTemperedDistribution v := by rw [besselPotential_zero, ContinuousLinearMap.id_apply]
  obtain ⟨S, V, hS, hV, hlim⟩ := domain_exists_mollify_tendsto_bessel 0 v v hzero
  have hsv (n : ℕ) : S n = V n := by
    have H := hV n
    rw [besselPotential_zero, ContinuousLinearMap.id_apply] at H
    exact (LinearMap.ker_eq_bot.mp Lp.ker_toTemperedDistributionCLM_eq_bot :
      Function.Injective ((Lp.toTemperedDistributionCLM ℂ (volume : Measure E) 2)).toLinearMap) H
  let back := (Lp.compMeasurePreservingₗᵢ ℝ _ toMP).toContinuousLinearMap.comp
    (Complex.reCLM.compLpL 2 volume)
  have hback (p : L) : ⇑(back p) =ᵐ[volume] fun x : Vec d => (p (WithLp.toLp 2 x)).re := by
    let r := Complex.reCLM.compLpL 2 volume p
    have hc : ⇑(back p) =ᵐ[volume] fun x : Vec d => r (WithLp.toLp 2 x) := by
      change ⇑(Lp.compMeasurePreserving _ toMP r) =ᵐ[volume] _
      simpa only [hm, Filter.EventuallyEq, Function.comp_apply] using
        Lp.coeFn_compMeasurePreserving r toMP
    refine hc.trans ?_
    have h := (PiLp.volume_preserving_toLp (Fin d)).quasiMeasurePreserving.ae_eq_comp
      (Complex.reCLM.coeFn_compLpL (p := 2) (μ := (volume : Measure E)) p)
    exact h.mono fun _ he => he
  have hvf : back v = f := by
    apply Lp.ext
    have he := (PiLp.volume_preserving_toLp (Fin d)).quasiMeasurePreserving.ae_eq_comp hv
    have h : ⇑(back v) =ᵐ[volume] ⇑f := by
      filter_upwards [hback v, he] with x ha hb
      exact ha.trans (congrArg Complex.re hb)
    simpa only [hm] using h
  refine ⟨fun n => back (V n), ?_, fun n => ?_⟩
  · rw [← hvf]
    exact back.continuous.continuousAt.tendsto.comp hlim
  · change ⇑(back (V n)) =ᵐ[volume] _
    rw [← hsv n]
    have hcomplex : ⇑(S n) =ᵐ[volume] fun x : E =>
        Complex.ofReal (dyadicSmooth n (fun y : E => f (WithLp.ofLp y)) x) :=
      (hS n).trans (.of_forall fun x => by
        change dyadicSmooth n (⇑v) x = Complex.ofReal (dyadicSmooth n (fun y : E => f (WithLp.ofLp y)) x)
        rw [← domain_ofReal_dyadic_smooth]
        exact congrFun (convolution_congr _ EventuallyEq.rfl hv) x)
    filter_upwards [hback (S n),
      (PiLp.volume_preserving_toLp (Fin d)).quasiMeasurePreserving.ae_eq_comp hcomplex]
        with x ha hb
    rw [yaglomMollify_eq, ha]
    exact congrArg Complex.re hb

/-- Smoothness of the mollified real representative. -/
theorem contDiff_yaglomMollify (n : ℕ) {f : Vec d → ℝ} (hf : LocallyIntegrable f volume) :
    ContDiff ℝ (⊤ : ℕ∞) (yaglomMollify n f) :=
  (physicalKernel_compact n).contDiff_convolution_right (ContinuousLinearMap.mul ℝ ℝ) hf (physicalKernel_smooth n)

/-- Mollification commutes with each whole-space weak partial derivative. -/
theorem fderiv_yaglomMollify_apply (n : ℕ) {f gi : Vec d → ℝ} {i : Fin d}
    (hf : LocallyIntegrable f volume) (hw : HasWeakPartialDerivOn univ i f gi) (x : Vec d) :
    fderiv ℝ (yaglomMollify n f) x (basisVec i) = yaglomMollify n gi x :=
  yaglom_weakPartial_fderiv_convolution_apply hf hw (physicalKernel_smooth n) (physicalKernel_compact n) x

/-- Convolution with the dyadic kernel preserves compact support. -/
theorem hasCompactSupport_yaglomMollify (n : ℕ) {f : Vec d → ℝ} (hf : HasCompactSupport f) :
    HasCompactSupport (yaglomMollify n f) := by
  refine HasCompactSupport.of_support_subset_isCompact
    (hf.isCompact.add (physicalKernel_compact n).isCompact) ?_
  exact (support_convolution_subset (ContinuousLinearMap.mul ℝ ℝ)).trans (Set.add_subset_add subset_closure subset_closure)

end SpontaneousStochasticity.Yaglom
