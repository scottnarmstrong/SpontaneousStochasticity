module

public import SpontaneousStochasticity.CurrentResults.Angular.Fields
public import SpontaneousStochasticity.Statements.Defs.Yaglom.HasWeakDivergence
import SpontaneousStochasticity.Domain.Close.BesselTest
import SpontaneousStochasticity.Yaglom.Local.SmoothOrbit
import SpontaneousStochasticity.Yaglom.Local.WeakDivergence
import Mathlib.Analysis.InnerProductSpace.Adjoint

/-! # The spatial product rule and divergence in the separation variable -/

@[expose] public section

namespace SpontaneousStochasticity.CurrentResults.Angular

noncomputable section

open Filter Homogenization MeasureTheory TemperedDistribution TopologicalSpace Yaglom
open scoped Distributions ENNReal SchwartzMap Topology

variable {d : ℕ}

local notation "E" => EVec d
local notation "L²" => Lp ℂ 2 (volume : Measure E)

variable {q s N A G : ℝ} {χ f h : Vec d → ℝ} {a : CurrentImage d}
  {g : WholeL2 d} {v w : Lp ℂ 2 (volume : Measure (EVec d))}

open scoped LineDeriv NNReal

def weighted (q : ℝ) (φ : 𝓢(E, ℂ)) : L² :=
  (SchwartzMap.fourierMultiplierCLM ℂ
    (fun x : E => Complex.ofReal ((1 + ‖x‖ ^ 2) ^ (q / 2))) φ).toLp 2 volume

theorem weighted_image (q : ℝ) (φ : 𝓢(E, ℂ))
    (hφ : ∀ x, φ x = Complex.ofReal (f (WithLp.ofLp x))) :
    Image q f (weighted q φ) := by
  refine ⟨φ.toLp 2 volume, ?_, Domain.domain_bessel_schwartz_toLp q φ⟩
  filter_upwards [φ.coeFn_toLp 2 volume] with x hx
  exact hx.trans (hφ x)

/-- A bounded multiplier on test images acts by its adjoint on current images. -/
private theorem derivative (q : ℝ) (T : L² →L[ℂ] L²) (u : L²) (φ : 𝓢(E, ℂ)) :
    let p := fun y => pair u (T (weighted q (local_schwartzTranslate φ y)))
    (∃ C : ℝ≥0, LipschitzWith C p) ∧ ContDiff ℝ 1 p ∧
    ∀ y z : E, fderiv ℝ p y z =
      pair u (T (weighted q (local_schwartzTranslate (∂_{z} φ) y))) := by
  let b := ContinuousLinearMap.adjoint T u
  let c := Complex.conjCLE.toContinuousLinearMap.compLp b
  let J := besselPotential E ℂ q (Lp.toTemperedDistribution c)
  have hJ : MemSobolev (-q) 2 J := by
    refine ⟨c, ?_⟩
    rw [show J = _ from rfl, besselPotential_besselPotential_apply, add_neg_cancel,
      besselPotential_zero, ContinuousLinearMap.id_apply]
  have he (ψ : 𝓢(E, ℂ)) : (J ψ).re = pair u (T (weighted q ψ)) := by
    rw [show J ψ = inner ℂ b (weighted q ψ) from Domain.domain_bessel_conj_lp_eval q b ψ]
    unfold b
    rw [ContinuousLinearMap.adjoint_inner_left]
    rfl
  obtain ⟨C, hL, hc, hD⟩ := local_current_smooth_derivative q J hJ φ
  simp_rw [he] at hL hc hD
  exact ⟨⟨C, hL⟩, hc, hD⟩

private noncomputable def realSchwartz (w : Vec d → ℝ)
    (hw : ContDiff ℝ (⊤ : ℕ∞) w) (hc : HasCompactSupport w) : 𝓢((EVec d), ℂ) :=
  let e : (EVec d) ≃L[ℝ] Vec d := PiLp.continuousLinearEquiv 2 ℝ _
  ((hc.comp_homeomorph e.toHomeomorph).comp_left (map_zero Complex.ofRealCLM)).toSchwartzMap
    (Complex.ofRealCLM.contDiff.comp (hw.comp e.contDiff))

private theorem realSchwartz_deriv {w : Vec d → ℝ}
    (hw : ContDiff ℝ (⊤ : ℕ∞) w) (hc : HasCompactSupport w) (i : Fin d) (x : (EVec d)) :
    (∂_{EuclideanSpace.single (𝕜 := ℝ) i 1} (realSchwartz w hw hc)) x =
      Complex.ofReal (fderiv ℝ w (WithLp.ofLp x) (basisVec i)) := by
  rw [SchwartzMap.lineDerivOp_apply_eq_fderiv]
  let e : (EVec d) ≃L[ℝ] Vec d := PiLp.continuousLinearEquiv 2 ℝ _
  have h := (Complex.ofRealCLM.hasFDerivAt.comp (e x)
    ((hw.differentiable (by simp) (e x)).hasFDerivAt)).comp x e.hasFDerivAt
  change HasFDerivAt (⇑(realSchwartz w hw hc)) _ x at h
  rw [h.fderiv]
  rfl

private theorem shifted_deriv (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hc : HasCompactSupport f)
    (y : E) (i : Fin d) (x : E) :
    local_schwartzTranslate (∂_{EuclideanSpace.single (𝕜 := ℝ) i 1} (realSchwartz f hf hc)) y x =
    Complex.ofReal (fderiv ℝ (shift f y) (WithLp.ofLp x) (basisVec i)) := by
  rw [local_schwartzTranslate_apply, realSchwartz_deriv]
  have h := ((hf.differentiable (by simp)
    (WithLp.ofLp x + WithLp.ofLp y)).hasFDerivAt).comp (WithLp.ofLp x)
      ((hasFDerivAt_id (WithLp.ofLp x)).add_const (WithLp.ofLp y))
  change HasFDerivAt (shift f y) _ (WithLp.ofLp x) at h
  rw [h.fderiv]
  rfl

/-- Apply the local source equation to the product with a compact smooth test.
The window itself may be identically one. -/
private theorem product (M : Window (1 - s) χ) (hχ : ContDiff ℝ (⊤ : ℕ∞) χ)
    (hs : WindowSource s a g χ) (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hc : HasCompactSupport f)
    (hv : Image (1 - s) f v) (D : CurrentImage d)
    (hD : ∀ i, Image (1 - s) (fun x => fderiv ℝ f x (basisVec i)) (D i)) :
    M.rhs a g f v = ∑ i, pair (a i) (M.T (D i)) := by
  obtain ⟨U, hU, hsrc⟩ := hs
  have ht : tsupport (fun x => χ x * f x) ⊆ tsupport χ := by
    apply closure_mono
    exact fun x hx hn => hx (mul_eq_zero_of_left hn _)
  let φ : 𝓓(U, ℝ) := ⟨fun x => χ x * f x, hχ.mul hf, hc.mul_left, ht.trans hU⟩
  have hφ (x : Vec d) (i : Fin d) :
      fderiv ℝ (⇑φ) x (basisVec i) =
        χ x * fderiv ℝ f x (basisVec i) + f x * fderiv ℝ χ x (basisVec i) := by
    change fderiv ℝ (χ * f) x _ = _
    rw [fderiv_mul (hχ.differentiable (by simp) x) (hf.differentiable (by simp) x),
      add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul]
  have hgrad (i : Fin d) : Image (1 - s) (fun x => fderiv ℝ (⇑φ) x (basisVec i))
      (M.T (D i) + M.D i v) := by
    simp_rw [hφ]
    exact (M.mul (hD i)).add (M.grad i hv)
  have he := dual_eq (hsrc φ).2 hgrad
  have hint : (∫ x, χ x * g x * f x) = ∫ x, g x * φ x := by
    apply integral_congr_ae
    filter_upwards with x
    change _ = g x * (χ x * f x)
    ring
  rw [Window.rhs, hint, he]
  simp only [Window.correction, pair, inner_add_right, Complex.add_re, Finset.sum_add_distrib,
    add_sub_cancel_right]

/-- For compact smooth data the diagonal derivatives sum to the corrected source
at every separation. This implies weak divergence on every separation ball. -/
theorem smooth_fields (M : Window (1 - s) χ) (hχ : ContDiff ℝ (⊤ : ℕ∞) χ)
    (hs : WindowSource s a g χ) (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hc : HasCompactSupport f) :
    ∃ V, Orbit (1 - s) f V ∧ ∀ r : PosReal, HasWeakDivergence
      (fun y : SepBall d r => M.flux a V y.1) (fun y => M.scalar a g f V y.1) := by
  let φ := realSchwartz f hf hc
  let V (y : E) := weighted (1 - s) (local_schwartzTranslate φ y)
  have hV : Orbit (1 - s) f V := by
    intro y
    apply weighted_image
    intro x
    rw [local_schwartzTranslate_apply]
    rfl
  let p (i : Fin d) (y : E) := pair (a i) (M.T (V y))
  let P (i : Fin d) (y : E) := p i y - p i 0
  let m (i : Fin d) : E := EuclideanSpace.single i 1
  let D (y : E) (i : Fin d) := weighted (1 - s) (local_schwartzTranslate (∂_{m i} φ) y)
  have hD (y : E) (i : Fin d) :
      Image (1 - s) (fun x => fderiv ℝ (shift f y) x (basisVec i)) (D y i) :=
    weighted_image _ _ (shifted_deriv hf hc y i)
  have hd (i : Fin d) := derivative (1 - s) M.T (a i) φ
  have hL (i : Fin d) : ∃ C : ℝ≥0, LipschitzWith C (P i) := by
    obtain ⟨C, hC⟩ := (hd i).1
    refine ⟨C, LipschitzWith.of_dist_le_mul fun x y => ?_⟩
    rw [show dist (P i x) (P i y) = dist (p i x) (p i y) by
      simp only [P, Real.dist_eq, sub_sub_sub_cancel_right]]
    exact hC.dist_le_mul x y
  have hP (i : Fin d) : ContDiff ℝ 1 (P i) := (hd i).2.1.sub contDiff_const
  have hdP (i : Fin d) (y : E) :
      fderiv ℝ (P i) y (m i) = pair (a i) (M.T (D y i)) := by
    unfold P
    rw [fderiv_sub_const]
    exact (hd i).2.2 y (m i)
  have he (y : E) : M.scalar a g f V y = ∑ i, fderiv ℝ (P i) y (m i) := by
    have hy : ContDiff ℝ (⊤ : ℕ∞) (shift f y) := hf.comp (contDiff_id.add contDiff_const)
    have hcy : HasCompactSupport (shift f y) :=
      hc.comp_homeomorph (Homeomorph.addRight (WithLp.ofLp y))
    simp_rw [hdP]
    exact product M hχ hs hy hcy (hV y) (D y) (hD y)
  refine ⟨V, hV, fun r => ?_⟩
  simp_rw [he]
  exact local_weakDivergence_of_smooth hL hP

end

end SpontaneousStochasticity.CurrentResults.Angular
