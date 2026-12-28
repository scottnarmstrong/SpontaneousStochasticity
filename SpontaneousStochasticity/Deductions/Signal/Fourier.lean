module

public import SpontaneousStochasticity.Deductions.Signal.Kernel
import SpontaneousStochasticity.Sharp.Spectrum.GaussianFourier
public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.MeasureTheory.Group.Prod

/-! # The Fourier transform of the cosine kernel in Proposition 2.12 -/

public section

namespace SpontaneousStochasticity.Deductions.Signal

open Homogenization MeasureTheory Set Sharp Sharp.Spectrum PathResults.FreeResponse
open BoundedContinuousFunction
open scoped ENNReal NNReal InnerProductSpace

noncomputable section

variable {d : ℕ} {R t : ℝ}

/-- The product Gaussian with parameter a has angular Fourier symbol exp(-a |ξ|²). -/
private theorem density_character {a : ℝ} (ha : 0 < a) (ξ : HilbertVec d) :
    (∫ x : Vec d, (Flip.density a x : ℂ) * innerProbChar (HilbertVec.ofVec x) ξ) =
      (Real.exp (-a * ‖ξ‖^2) : ℂ) := by
  have hm : Measurable (fun x : Vec d => ENNReal.ofReal (Flip.density a x)) :=
    (density_joint measurable_const measurable_id).ennreal_ofReal
  have h := heatLaw_character a.toNNReal ξ
  rw [heatLaw, Flip.gaussian_product_density a ha, Real.coe_toNNReal _ ha.le,
    integral_withDensity_eq_integral_toReal_smul hm
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)] at h
  refine (integral_congr_ae (ae_of_all _ fun x => ?_)).trans h
  rw [ENNReal.toReal_ofReal (Flip.density_nonneg _ _), Complex.real_smul,
    innerProbChar_apply, innerProbChar_apply, real_inner_comm]

private theorem continuous_character (ξ : HilbertVec d) :
    Continuous (fun x : Vec d => innerProbChar (HilbertVec.ofVec x) ξ) := by
  have hc : Continuous (fun x : Vec d => innerProbChar ξ (HilbertVec.ofVec x)) :=
    (innerProbChar ξ).continuous.comp (PiLp.continuous_toLp 2 (fun _ : Fin d => ℝ))
  have he (x : Vec d) : innerProbChar (HilbertVec.ofVec x) ξ =
      innerProbChar ξ (HilbertVec.ofVec x) := by
    rw [innerProbChar_apply, innerProbChar_apply, real_inner_comm]
  simpa only [he] using hc

private theorem norm_character (x ξ : HilbertVec d) : ‖innerProbChar x ξ‖ = 1 := by
  rw [innerProbChar_apply, Complex.norm_exp_ofReal_mul_I]

private theorem shifted_integrable (R a : ℝ) (ξ ζ : HilbertVec d) :
    Integrable (fun p : Pair d => (weight R a p : ℂ) *
      (innerProbChar (HilbertVec.ofVec p.2) ξ *
        innerProbChar (HilbertVec.ofVec (p.1-p.2)) ζ)) (pairVol d) := by
  have hi (b : ℝ) (η : HilbertVec d) :
      Integrable (fun x : Vec d => (Flip.density b x : ℂ) *
        innerProbChar (HilbertVec.ofVec x) η) := by
    refine (Flip.density_integrable b).mono' ((density_joint measurable_const measurable_id
      ).complex_ofReal.mul (continuous_character η).measurable).aestronglyMeasurable ?_
    exact ae_of_all _ fun x => by
      simp only [norm_mul, Complex.norm_real, norm_character, mul_one]
      rw [Real.norm_of_nonneg (Flip.density_nonneg _ _)]
  have h := (measurePreserving_prod_sub_swap (volume : Measure (Vec d)) volume
    ).integrable_comp_of_integrable ((hi (R^2) ξ).mul_prod (hi a ζ))
  refine h.congr (ae_of_all _ fun p => ?_)
  dsimp only [Function.comp_apply, PathResults.FreeResponse.weight]
  push_cast
  ring

private theorem shifted_integral (hR : 0 < R) {a : ℝ} (ha : 0 < a) (ξ ζ : HilbertVec d) :
    (∫ p : Pair d, (weight R a p : ℂ) *
      (innerProbChar (HilbertVec.ofVec p.2) ξ *
        innerProbChar (HilbertVec.ofVec (p.1-p.2)) ζ) ∂pairVol d) =
      (Real.exp (-(R^2) * ‖ξ‖^2) : ℂ) * (Real.exp (-a * ‖ζ‖^2) : ℂ) := by
  let F (p : Pair d) := ((Flip.density (R^2) p.1 : ℂ) *
    innerProbChar (HilbertVec.ofVec p.1) ξ) *
    ((Flip.density a p.2 : ℂ) * innerProbChar (HilbertVec.ofVec p.2) ζ)
  have hm := measurePreserving_prod_sub_swap (volume : Measure (Vec d)) volume
  have hF : Measurable F := ((density_joint measurable_const measurable_fst).complex_ofReal.mul
    ((continuous_character ξ).measurable.comp measurable_fst)).mul
    ((density_joint measurable_const measurable_snd).complex_ofReal.mul
      ((continuous_character ζ).measurable.comp measurable_snd))
  calc
    _ = ∫ p : Pair d, F (p.2, p.1-p.2) ∂pairVol d := by
      apply integral_congr_ae
      exact ae_of_all _ fun p => by simp only [F, PathResults.FreeResponse.weight, Complex.ofReal_mul]; ring
    _ = ∫ p : Pair d, F p ∂pairVol d := by
      exact (integral_map hm.measurable.aemeasurable
        (hm.map_eq.symm ▸ hF.aestronglyMeasurable)).symm.trans
          (congrArg (fun μ => ∫ p, F p ∂μ) hm.map_eq)
    _ = _ := by
      unfold F pairVol
      rw [integral_prod_mul (f := fun x => (Flip.density (R^2) x : ℂ) *
        innerProbChar (HilbertVec.ofVec x) ξ)
        (g := fun x => (Flip.density a x : ℂ) * innerProbChar (HilbertVec.ofVec x) ζ),
        density_character (sq_pos_of_pos hR) ξ, density_character ha ζ]

private theorem character_shift (i : Fin d) (ξ : HilbertVec d) (u : ℝ) (y x : Vec d) :
    innerProbChar (HilbertVec.ofVec y) ξ *
      (Real.cos (u * (y-x) i) : ℂ) =
      (innerProbChar (HilbertVec.ofVec x) ξ *
        innerProbChar (HilbertVec.ofVec (y-x)) (ξ + u • EuclideanSpace.single i 1) +
       innerProbChar (HilbertVec.ofVec x) ξ *
        innerProbChar (HilbertVec.ofVec (y-x)) (ξ - u • EuclideanSpace.single i 1)) / 2 := by
  have hy : HilbertVec.ofVec y = HilbertVec.ofVec x + HilbertVec.ofVec (y-x) := by
    ext k
    change y k = x k + (y k - x k)
    ring
  rw [Complex.ofReal_cos, Complex.cos]
  simp only [innerProbChar_apply, hy, inner_add_right, inner_add_left, inner_sub_left,
    real_inner_smul_left, EuclideanSpace.inner_single_left, conj_trivial, one_mul]
  change Complex.exp (↑(inner ℝ ξ (HilbertVec.ofVec x) + inner ℝ ξ (HilbertVec.ofVec (y-x))) *
      Complex.I) * _ = _
  simp only [Complex.ofReal_add, Complex.ofReal_sub, Complex.ofReal_mul, add_mul, sub_mul, neg_mul,
    Complex.exp_add, Complex.exp_sub, Complex.exp_neg]
  ring

private theorem exp_shift_average (ξ : HilbertVec d) (i : Fin d) (a u : ℝ) :
    Real.exp (a*u^2) *
      ((Real.exp (-a * ‖ξ + u • EuclideanSpace.single i 1‖^2) +
        Real.exp (-a * ‖ξ - u • EuclideanSpace.single i 1‖^2))/2) =
      Real.exp (-a * ‖ξ‖^2) * Real.cosh (2*a*u*ξ i) := by
  have he : ‖(u • EuclideanSpace.single i (1 : ℝ) : HilbertVec d)‖^2 = u^2 := by
    rw [norm_smul]
    simp [Real.norm_eq_abs, sq_abs]
  have hi : inner ℝ ξ (u • EuclideanSpace.single i (1 : ℝ)) = u * ξ i := by
    simp [real_inner_smul_right, EuclideanSpace.inner_single_right]
  have hp : Real.exp (a*u^2) * Real.exp (-a * ‖ξ + u • EuclideanSpace.single i 1‖^2) =
      Real.exp (-a * ‖ξ‖^2) * Real.exp (-(2*a*u*ξ i)) := by
    rw [norm_add_sq_real, he, hi, ← Real.exp_add, ← Real.exp_add]
    congr 1
    ring
  have hm : Real.exp (a*u^2) * Real.exp (-a * ‖ξ - u • EuclideanSpace.single i 1‖^2) =
      Real.exp (-a * ‖ξ‖^2) * Real.exp (2*a*u*ξ i) := by
    rw [norm_sub_sq_real, he, hi, ← Real.exp_add, ← Real.exp_add]
    congr 1
    ring
  rw [Real.cosh_eq, ← mul_div_assoc, mul_add, hp, hm, ← mul_add, add_comm, mul_div_assoc]

private theorem compensated_slice (i : Fin d) (ξ : HilbertVec d)
    (hR : 0 < R) {a : ℝ} (ha : 0 < a) (u : ℝ) :
    (∫ p : Pair d, (↑(weight R a p * (Real.exp (a*u^2) * Real.cos (u * (p.1-p.2) i))) : ℂ) *
      innerProbChar (HilbertVec.ofVec p.1) ξ ∂pairVol d) =
      (↑(Real.exp (-(R^2) * ‖ξ‖^2) * Real.exp (-a * ‖ξ‖^2) *
        Real.cosh (2*a*u*ξ i)) : ℂ) := by
  let J (ζ : HilbertVec d) (p : Pair d) := (weight R a p : ℂ) *
    (innerProbChar (HilbertVec.ofVec p.2) ξ * innerProbChar (HilbertVec.ofVec (p.1-p.2)) ζ)
  calc
    _ = ∫ p : Pair d, (Real.exp (a*u^2) : ℂ) *
        ((J (ξ + u • EuclideanSpace.single i 1) p +
          J (ξ - u • EuclideanSpace.single i 1) p) / 2) ∂pairVol d := by
      apply integral_congr_ae
      exact ae_of_all _ fun p => by
        have hc := character_shift i ξ u p.1 p.2
        calc
          _ = (weight R a p : ℂ) * (Real.exp (a*u^2) : ℂ) *
              (innerProbChar (HilbertVec.ofVec p.1) ξ * (Real.cos (u*(p.1-p.2) i) : ℂ)) := by
            push_cast only [Complex.ofReal_mul]
            ring
          _ = _ := by rw [hc]; unfold J; ring
    _ = _ := by
      rw [integral_const_mul, integral_div, integral_add (shifted_integrable R a ξ _)
        (shifted_integrable R a ξ _)]
      rw [shifted_integral hR ha, shifted_integral hR ha, ← mul_add, ← mul_div_assoc,
        mul_left_comm, mul_div_assoc]
      norm_cast
      rw [mul_assoc, mul_div_assoc, exp_shift_average]

/-- The angular Fourier transform of the spatial kernel. -/
@[expose] def multiplier (i : Fin d) (R t : ℝ) (ξ : HilbertVec d) : ℂ :=
  ∫ y : Vec d, (kappa i R t y : ℂ) * innerProbChar (HilbertVec.ofVec y) ξ

/-- The real multiplier after cancellation of the two heat damping factors. -/
@[expose] def symbol (i : Fin d) (R t : ℝ) (ξ : HilbertVec d) : ℝ :=
  ∫ s in Ioc 0 t, Real.exp (-(R^2) * ‖ξ‖^2) * Real.exp (-(s*(R^2/t)) * ‖ξ‖^2) *
    (Real.cosh (4 * (s*(R^2/t)) * ξ i / R) - Real.cosh (2 * (s*(R^2/t)) * ξ i / R))

private theorem fourier_slice (i : Fin d) (ξ : HilbertVec d)
    (hR : 0 < R) (ht : 0 < t) {s : ℝ} (hs : 0 < s) :
    (∫ p : Pair d, (signedDensity i R t (s,p) : ℂ) *
      innerProbChar (HilbertVec.ofVec p.1) ξ ∂pairVol d) =
      (↑(Real.exp (-(R^2) * ‖ξ‖^2) * Real.exp (-(s*(R^2/t)) * ‖ξ‖^2) *
        (Real.cosh (4 * (s*(R^2/t)) * ξ i / R) -
          Real.cosh (2 * (s*(R^2/t)) * ξ i / R))) : ℂ) := by
  let a := s*(R^2/t)
  have ha : 0 < a := by dsimp [a]; positivity
  let F (n : ℝ) (p : Pair d) := (↑(weight R a p * wave i n R t s (p.1-p.2)) : ℂ) *
    innerProbChar (HilbertVec.ofVec p.1) ξ
  have hF (n : ℝ) : Integrable (F n) (pairVol d) := by
    have hm : Measurable (fun p : Pair d => wave i n R t s (p.1-p.2)) := by
      simp only [wave, Pi.sub_apply]
      fun_prop
    refine ((weight_mass d hR ha).1.mul_const (Real.exp (n^2*(s/t)))).mono'
      (((density_joint measurable_const measurable_snd).mul
        (density_joint measurable_const (measurable_fst.sub measurable_snd))).mul
        hm |>.complex_ofReal.mul ((continuous_character ξ).measurable.comp
          measurable_fst) |>.aestronglyMeasurable) ?_
    exact ae_of_all _ fun p => by
      simp only [F, wave, norm_mul, norm_character, mul_one, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (weight_pos ..), abs_of_pos (Real.exp_pos _)]
      rw [← mul_assoc]
      exact mul_le_of_le_one_right (mul_nonneg (weight_pos ..) (Real.exp_nonneg _))
        (Real.abs_cos_le_one _)
  have he (n : ℝ) :
      (∫ p, F n p ∂pairVol d) =
        (↑(Real.exp (-(R^2) * ‖ξ‖^2) * Real.exp (-a * ‖ξ‖^2) *
          Real.cosh (2*a*n*ξ i/R)) : ℂ) := by
    have hd : a*(n/R)^2 = n^2*(s/t) := by dsimp [a]; field_simp
    have hp (z : ℝ) : n/R*z = n*z/R := by ring
    have hc : 2*a*(n/R)*ξ i = 2*a*n*ξ i/R := by ring
    simpa only [hd, hp, hc, F, wave] using compensated_slice i ξ hR ha (n/R)
  calc
    _ = ∫ p, F 2 p - F 1 p ∂pairVol d := by
      apply integral_congr_ae
      exact ae_of_all _ fun p => by simp only [F, signedDensity, base, a]; push_cast; ring
    _ = _ := by
      rw [integral_sub (hF 2) (hF 1), he, he, ← Complex.ofReal_sub, ← mul_sub]
      norm_num only [mul_one]
      rw [show 2*a*2*ξ i/R = 4*a*ξ i/R by ring]

/-- At every angular frequency the kernel transform is the compensated cosh integral. -/
theorem multiplier_eq (i : Fin d) (hR : 0 < R) (ht : 0 < t) (ξ : HilbertVec d) :
    multiplier i R t ξ = (symbol i R t ξ : ℂ) := by
  let F (p : Cylinder d) := (signedDensity i R t p : ℂ) *
    innerProbChar (HilbertVec.ofVec p.2.1) ξ
  have h := signedDensity_integrable i hR ht
  have hF : Integrable F (cyl d t) := h.norm.mono'
    ((Complex.continuous_ofReal.comp_aestronglyMeasurable h.aestronglyMeasurable).mul
      ((continuous_character ξ).measurable.comp measurable_snd.fst).aestronglyMeasurable)
    (ae_of_all _ fun p => by simp [F, norm_character])
  have he : multiplier i R t ξ = ∫ p, F p ∂cyl d t := by
    rw [marginal_eq hF, multiplier]
    apply integral_congr_ae
    exact ae_of_all _ fun y => by
      simp only [F, kappa, integral_mul_const, integral_complex_ofReal]
  rw [he, integral_prod _ hF, symbol, ← integral_complex_ofReal]
  apply setIntegral_congr_fun measurableSet_Ioc
  exact fun s hs => fourier_slice i ξ hR ht hs.1

end

end SpontaneousStochasticity.Deductions.Signal
