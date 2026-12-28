module

public import SpontaneousStochasticity.PathResults.GreenVariation.Real
import SpontaneousStochasticity.PathResults.GreenVariation.Pairing
import SpontaneousStochasticity.Sharp.Elliptic.ShellBounds
import SpontaneousStochasticity.Viscous.Exist.Representative
import SpontaneousStochasticity.Viscous.Data.Series
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! # The complex bilinear estimate for the Green variation -/

public section

namespace SpontaneousStochasticity.PathResults.GreenVariation

open Homogenization Homogenization.Book.Ch02 MeasureTheory Set Viscous Sharp Sharp.Elliptic
open Algsuperdiff.Section4.Support DivergenceFormProcess.Form
open scoped ENNReal Matrix.Norms.Elementwise

variable {d : ℕ}

variable {Q : Set (Vec d)} {f : Wave d}

theorem re_lap (f : Wave d) (x : Vec d) :
    (lap f x).re = euclideanCoordLaplacian (fun y => (f y).re) x := by
  simp [lap]

theorem re_deriv (hf : ContDiff ℝ (⊤ : ℕ∞) f) (x b : Vec d) :
    (fderiv ℝ f x b).re = fderiv ℝ (fun y => (f y).re) x b := by
  have he := (Complex.reCLM.hasFDerivAt.comp x
    (hf.differentiable (by simp) x).hasFDerivAt).fderiv
  exact (congrArg (fun L : Vec d →L[ℝ] ℝ => L b) he).symm

theorem re_test (hf : boundaryWave Q f) : Test Q (fun x => (f x).re) := by
  refine ⟨Complex.reCLM.contDiff.comp hf.1, ?_, ?_, ?_, ?_⟩
  · intro x hx hn
    simp [hf.2.1 x hx hn]
  · exact fun x hx => (Complex.abs_re_le_norm _).trans (hf.2.2 x hx).1
  · intro x hx b
    rw [← re_deriv hf.1]
    exact (Complex.abs_re_le_norm _).trans (((fderiv ℝ f x).le_opNorm b).trans
      (mul_le_of_le_one_left (norm_nonneg _) (hf.2.2 x hx).2.1))
  · intro x hx
    rw [← re_lap]
    exact (Complex.abs_re_le_norm _).trans (hf.2.2 x hx).2.2

theorem im_lap (f : Wave d) (x : Vec d) :
    (lap f x).im = euclideanCoordLaplacian (fun y => (f y).im) x := by
  simp [lap]

theorem im_deriv (hf : ContDiff ℝ (⊤ : ℕ∞) f) (x b : Vec d) :
    (fderiv ℝ f x b).im = fderiv ℝ (fun y => (f y).im) x b := by
  have he := (Complex.imCLM.hasFDerivAt.comp x
    (hf.differentiable (by simp) x).hasFDerivAt).fderiv
  exact (congrArg (fun L : Vec d →L[ℝ] ℝ => L b) he).symm

theorem im_test (hf : boundaryWave Q f) : Test Q (fun x => (f x).im) := by
  refine ⟨Complex.imCLM.contDiff.comp hf.1, ?_, ?_, ?_, ?_⟩
  · intro x hx hn
    simp [hf.2.1 x hx hn]
  · exact fun x hx => (Complex.abs_im_le_norm _).trans (hf.2.2 x hx).1
  · intro x hx b
    rw [← im_deriv hf.1]
    exact (Complex.abs_im_le_norm _).trans (((fderiv ℝ f x).le_opNorm b).trans
      (mul_le_of_le_one_left (norm_nonneg _) (hf.2.2 x hx).2.1))
  · intro x hx
    rw [← im_lap]
    exact (Complex.abs_im_le_norm _).trans (hf.2.2 x hx).2.2

theorem continuous_lap (hf : ContDiff ℝ (⊤ : ℕ∞) f) : Continuous (lap f) := by
  have hr : ContDiff ℝ (⊤ : ℕ∞) (fun x => (f x).re) := Complex.reCLM.contDiff.comp hf
  have hi : ContDiff ℝ (⊤ : ℕ∞) (fun x => (f x).im) := Complex.imCLM.contDiff.comp hf
  exact (Complex.continuous_ofReal.comp (contDiff_euclideanCoordLaplacian hr).continuous).add
    ((Complex.continuous_ofReal.comp (contDiff_euclideanCoordLaplacian hi).continuous).mul continuous_const)

private theorem component_product {r : ℝ} {u v : Wave d}
    (hu : Continuous u) (hv : Continuous v) (P S : ℂ →L[ℝ] ℝ) :
    IntegrableOn (fun x => P (u x) * S (v x)) (openCube 0 r) :=
  cube_integrable ((P.continuous.comp hu).mul (S.continuous.comp hv))

private theorem product_re {r : ℝ} {u v : Wave d} (hu : Continuous u) (hv : Continuous v) :
    (∫ x in openCube 0 r, u x * v x).re = (∫ x in openCube 0 r, (u x).re * (v x).re) -
      ∫ x in openCube 0 r, (u x).im * (v x).im := by
  have h : IntegrableOn (fun x => u x * v x) (openCube 0 r) := cube_integrable (hu.mul hv)
  refine (integral_re h).symm.trans ?_
  simp only [RCLike.re_eq_complex_re, Complex.mul_re]
  exact integral_sub (component_product hu hv Complex.reCLM Complex.reCLM)
    (component_product hu hv Complex.imCLM Complex.imCLM)

private theorem product_im {r : ℝ} {u v : Wave d} (hu : Continuous u) (hv : Continuous v) :
    (∫ x in openCube 0 r, u x * v x).im = (∫ x in openCube 0 r, (u x).re * (v x).im) +
      ∫ x in openCube 0 r, (u x).im * (v x).re := by
  have h : IntegrableOn (fun x => u x * v x) (openCube 0 r) := cube_integrable (hu.mul hv)
  refine (integral_im h).symm.trans ?_
  simp only [RCLike.im_eq_complex_im, Complex.mul_im]
  exact integral_add (component_product hu hv Complex.reCLM Complex.imCLM)
    (component_product hu hv Complex.imCLM Complex.reCLM)

private theorem bilinear {r a B : ℝ} {u v w z : Wave d}
    (hu : Continuous u) (hv : Continuous v) (hw : Continuous w) (hz : Continuous z)
    (hrere : |a^2 * (∫ x in openCube 0 r, (u x).re * (v x).re) -
      2 * ∫ x in openCube 0 r, (w x).re * (z x).re| ≤ B)
    (hreim : |a^2 * (∫ x in openCube 0 r, (u x).re * (v x).im) -
      2 * ∫ x in openCube 0 r, (w x).re * (z x).im| ≤ B)
    (himre : |a^2 * (∫ x in openCube 0 r, (u x).im * (v x).re) -
      2 * ∫ x in openCube 0 r, (w x).im * (z x).re| ≤ B)
    (himim : |a^2 * (∫ x in openCube 0 r, (u x).im * (v x).im) -
      2 * ∫ x in openCube 0 r, (w x).im * (z x).im| ≤ B) :
    ‖(a : ℂ)^2 * (∫ x in openCube 0 r, u x * v x) -
      2 * ∫ x in openCube 0 r, w x * z x‖ ≤ 4 * B := by
  apply (Complex.norm_le_abs_re_add_abs_im _).trans
  rw [← Complex.ofReal_pow]
  simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.re_ofNat, Complex.im_ofNat,
    zero_mul, add_zero, sub_zero, product_re hu hv, product_im hu hv,
    product_re hw hz, product_im hw hz]
  rw [mul_sub, mul_sub, sub_sub_sub_comm, mul_add, mul_add, add_sub_add_comm]
  exact (add_le_add (abs_sub _ _) (abs_add_le _ _)).trans
    ((add_le_add (add_le_add hrere himim) (add_le_add hreim himre)).trans_eq (by ring))

/-- Pointwise control for an arbitrary representative follows from the
operator bound on one choice of the Green difference. -/
theorem green_control (hop : greenOperatorStmt) (hd : 2 ≤ d) {γ r a b : ℝ}
    (hg : 0 < γ ∧ γ ≤ 1/32) (hr : 0 < r) (ha : 0 < a) (hb : 0 ≤ b)
    (j : OmegaReg d γ) (ν : Ioi (0 : ℝ))
    {G H : Wave d → Wave d}
    (hG : greenDifference (openCube 0 r) ν a (anchoredStream hg j) G)
    (hH : greenDifference (openCube 0 r) ν a (anchoredStream hg j) H)
    (hN : greenNorm (openCube 0 r) H ≤ ENNReal.ofReal b)
    (hf : boundaryWave (openCube 0 r) f) :
    MemLp (lap f) ∞ (volume.restrict (openCube 0 r)) ∧ ∀ x ∈ openCube 0 r, ‖G (lap f) x‖ ≤ b := by
  have hQ := viscousCube_domain (0 : Vec d) r
  have h : ∀ᵐ x ∂volume.restrict (openCube 0 r), ‖lap f x‖ ≤ 1 := by
    filter_upwards [ae_restrict_mem hQ.isOpen.measurableSet] with x hx using (hf.2.2 x hx).2.2
  have hm := memLp_top_of_bound (continuous_lap hf.1).aestronglyMeasurable _ h
  have hn : eLpNorm (lap f) ∞ (volume.restrict (openCube 0 r)) ≤ 1 := by
    rw [eLpNorm_exponent_top hm.aestronglyMeasurable]
    simpa only [ENNReal.ofReal_one] using eLpNormEssSup_le_of_ae_bound h
  have ho := (hop d hd 0 r ν a hr ν.2 ha _ (anchoredStream_continuous hg j).continuousOn
    (fun x _ => anchoredStream_skew hg j x)).2 H hH
  obtain ⟨-, -, hx, he, -⟩ := ho.2 _ hm
  refine ⟨hm, fun x hmem => ?_⟩
  rw [← he G hG, ← ENNReal.ofReal_le_ofReal_iff hb, ofReal_norm]
  exact (hx x hmem).trans ((mul_le_mul' hN hn).trans_eq (mul_one _))

/-- The four real estimates give the complex bilinear first variation
with one constant, independent of both waves and of the Green choices. -/
theorem complex_variation (hop : greenOperatorStmt) (d : ℕ) (hd : 2 ≤ d) (R : ℝ) (hR : 0 ≤ R) :
    ∃ C : ℝ, 0 < C ∧
    ∀ {γ : ℝ} (hg : 0 < γ ∧ γ ≤ 1/32) (j : regularPair d γ)
      (m : ℤ) (ν : Ioi (0 : ℝ)) (s a T δ : ℝ), Bounds hg j m ν s a R T δ →
      let l := (3 : ℝ)^m
      let Q := openCube (0 : Vec d) l
      let k' := anchoredStream hg ⟨flipZero j.1, j.2.2⟩
      (∃ H, greenDifference Q ν a k' H ∧ greenNorm Q H ≤ ENNReal.ofReal (δ * l^2 * a⁻¹)) →
      ∀ G G', greenDifference Q ν a (anchoredStream hg ⟨j.1, j.2.1⟩) G →
        greenDifference Q ν a k' G' →
      ∀ f g : Wave d, boundaryWave Q f → boundaryWave Q g →
        let B := fun x => lap g x * (G (lap f) x - G' (lap f) x)
        let D := fun x => g x * fderiv ℝ f x (drift j.1 x)
        IntegrableOn B Q ∧ IntegrableOn D Q ∧
        ‖(a : ℂ)^2 * (∫ x in Q, B x) - 2 * ∫ x in Q, D x‖ ≤ C * T * δ * l^(d+3) := by
  let : NeZero d := ⟨by omega⟩
  obtain ⟨C, hC, hreal⟩ := real_variation d hd R hR
  refine ⟨4 * C, by positivity, ?_⟩
  intro γ hg j m ν s a T δ h l Q k' hnorm G G' hG hG' f g hf htest B D
  obtain ⟨H, hH, hn⟩ := hnorm
  have ha := h.pos
  have hl : 0 < l := zero_lt_one.trans_le h.side
  have hδ := (abs_nonneg _).trans h.close
  obtain ⟨hm, hb⟩ := green_control hop hd hg hl ha (by positivity) ⟨flipZero j.1, j.2.2⟩
    ν hG' hH hn hf
  obtain ⟨u, v, hu, hv, he⟩ := hG _ hm
  obtain ⟨u', v', hu', hv', he'⟩ := hG' _ hm
  let z := fun x => G (lap f) x - G' (lap f) x
  have hc (w : Wave d) (hr : Continuous fun x => (w x).re) (hi : Continuous fun x => (w x).im) :
      Continuous w := by
    simpa only [Complex.re_add_im] using
      (show Continuous (fun x => ((w x).re : ℂ) + ((w x).im : ℂ) * Complex.I) from
        (Complex.continuous_ofReal.comp hr).add
      ((Complex.continuous_ofReal.comp hi).mul (continuous_const (y := Complex.I))))
  have hz : Continuous z := by
    dsimp only [z]
    rw [he, he']
    exact ((hc u hu.1.1 hu.2.1).sub (hc v hv.1.1 hv.2.1)).sub
      ((hc u' hu'.1.1 hu'.2.1).sub (hc v' hv'.1.1 hv'.2.1))
  have hdv := (hf.1.continuous_fderiv (by simp)).clm_apply (continuous_drift j.1)
  refine ⟨cube_integrable ((continuous_lap htest.1).mul hz),
    cube_integrable (htest.1.continuous.mul hdv), ?_⟩
  have aux (F W p p' q q' Z : Vec d → ℝ) (hF : Test Q F) (hW : Test Q W)
      (hp : represents Q ν 0 (anchoredStream hg ⟨j.1, j.2.1⟩) (euclideanCoordLaplacian F) p)
      (hp' : represents Q ν 0 k' (euclideanCoordLaplacian F) p')
      (hq : represents Q a 0 0 (euclideanCoordLaplacian F) q)
      (hq' : represents Q a 0 0 (euclideanCoordLaplacian F) q')
      (hZ : ∀ x, Z x = (p x - q x) - (p' x - q' x))
      (herr : ∀ x ∈ Q, |p' x - q' x| ≤ δ * l^2 * a⁻¹) :
      |a^2 * (∫ x in Q, euclideanCoordLaplacian W x * Z x) -
        2 * ∫ x in Q, W x * fderiv ℝ F x (drift j.1 x)| ≤ C * T * δ * l^(d+3) := by
    have h₀ := reference hl ha hF hq
    have h₁ := reference hl ha hF hq'
    have hze : (∫ x in Q, euclideanCoordLaplacian W x * Z x) =
        ∫ x in Q, euclideanCoordLaplacian W x * (p x - p' x) := by
      apply setIntegral_congr_fun (viscousCube_domain 0 l).isOpen.measurableSet
      intro x hx
      dsimp only
      rw [hZ, h₀ hx, h₁ hx, sub_sub_sub_cancel_right]
    rw [hze]
    apply hreal hg j m ν s a T δ h F W p p' hF hW hp hp'
    intro x hx
    simpa only [h₁ hx] using herr x hx
  simp only [greenValue, re_lap, im_lap] at hu hu' hv hv'
  rw [show 4 * C * T * δ * l^(d+3) = 4 * (C * T * δ * l^(d+3)) by ring]
  apply bilinear (continuous_lap htest.1) hz htest.1.continuous hdv
  · simp_rw [re_lap, re_deriv hf.1]
    exact aux _ _ _ _ _ _ _ (re_test hf) (re_test htest) hu.1 hu'.1 hv.1 hv'.1
      (fun x => by simp [z, he, he', Complex.sub_re])
      (fun x hx => by
        have h₀ := (Complex.abs_re_le_norm _).trans (hb x hx)
        simpa only [he', Pi.sub_apply, Complex.sub_re] using h₀)
  · simp_rw [re_lap, im_deriv hf.1]
    exact aux _ _ _ _ _ _ _ (im_test hf) (re_test htest) hu.2 hu'.2 hv.2 hv'.2
      (fun x => by simp [z, he, he', Complex.sub_im])
      (fun x hx => by
        have h₀ := (Complex.abs_im_le_norm _).trans (hb x hx)
        simpa only [he', Pi.sub_apply, Complex.sub_im] using h₀)
  · simp_rw [im_lap, re_deriv hf.1]
    exact aux _ _ _ _ _ _ _ (re_test hf) (im_test htest) hu.1 hu'.1 hv.1 hv'.1
      (fun x => by simp [z, he, he', Complex.sub_re])
      (fun x hx => by
        have h₀ := (Complex.abs_re_le_norm _).trans (hb x hx)
        simpa only [he', Pi.sub_apply, Complex.sub_re] using h₀)
  · simp_rw [im_lap, im_deriv hf.1]
    exact aux _ _ _ _ _ _ _ (im_test hf) (im_test htest) hu.2 hu'.2 hv.2 hv'.2
      (fun x => by simp [z, he, he', Complex.sub_im])
      (fun x hx => by
        have h₀ := (Complex.abs_im_le_norm _).trans (hb x hx)
        simpa only [he', Pi.sub_apply, Complex.sub_im] using h₀)

end SpontaneousStochasticity.PathResults.GreenVariation
