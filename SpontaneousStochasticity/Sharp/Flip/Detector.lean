module

public import SpontaneousStochasticity.Sharp.Interfaces
import SpontaneousStochasticity.Fit.Measurability
import Homogenization.Sobolev.Fractional.ContinuousInterpolation.UnitCubeGeometry
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-! # A bounded two-frequency test for departure from Gaussianity -/

public section

namespace SpontaneousStochasticity.Sharp.Flip

open Homogenization MeasureTheory ProbabilityTheory Set
open scoped BoundedContinuousFunction ComplexConjugate

noncomputable section

variable {d : ℕ}

private def trig (i : Fin d) (n : ℝ) (sine : Bool) : Vec d →ᵇ ℝ :=
  if sine then
    BoundedContinuousFunction.mkOfBound
      ⟨fun x : Vec d => Real.sin (n * x i), by fun_prop⟩ 2
      (fun x y => by
        change |Real.sin (n * x i) - Real.sin (n * y i)| ≤ 2
        exact (abs_sub _ _).trans (by linarith [Real.abs_sin_le_one (n * x i), Real.abs_sin_le_one (n * y i)]))
  else
    BoundedContinuousFunction.mkOfBound
      ⟨fun x : Vec d => Real.cos (n * x i), by fun_prop⟩ 2
      (fun x y => by
        change |Real.cos (n * x i) - Real.cos (n * y i)| ≤ 2
        exact (abs_sub _ _).trans (by linarith [Real.abs_cos_le_one (n * x i), Real.abs_cos_le_one (n * y i)]))

private theorem trig_apply (i : Fin d) (n : ℝ) (sine : Bool) (x : Vec d) :
    trig i n sine x = if sine then Real.sin (n * x i) else Real.cos (n * x i) := by
  cases sine <;> simp [trig]

private theorem trig_norm (i : Fin d) (n : ℝ) (sine : Bool) :
    ‖trig i n sine‖ ≤ 1 := by
  apply (BoundedContinuousFunction.norm_le (by norm_num)).2
  intro x
  rw [Real.norm_eq_abs, trig_apply]
  cases sine <;> simp [Real.abs_sin_le_one, Real.abs_cos_le_one]

private theorem trig_lip (i : Fin d) (n : ℝ) (hn : 0 ≤ n) (sine : Bool)
    (x y : Vec d) : |trig i n sine x - trig i n sine y| ≤ n * euclideanDist x y := by
  have hc : |x i - y i| ≤ euclideanDist x y := by
    rw [← Real.dist_eq]
    exact (dist_le_pi_dist x y i).trans (dist_le_euclideanDist x y)
  have he : |n * x i - n * y i| ≤ n * euclideanDist x y := by
    rw [← mul_sub, abs_mul, abs_of_nonneg hn]
    exact mul_le_mul_of_nonneg_left hc hn
  cases sine
  · simpa only [trig_apply, Bool.false_eq_true, ite_false] using
      (Real.abs_cos_sub_cos_le (n * x i) (n * y i)).trans he
  · simpa only [trig_apply, ite_true] using
      (Real.abs_sin_sub_sin_le (n * x i) (n * y i)).trans he

/-- The characteristic function of the selected coordinate at frequency `n`. -/
def frequency (i : Fin d) (n : ℝ) (μ : ProbabilityMeasure (Vec d)) : ℂ :=
  ∫ x, Complex.exp ((↑(n * x i) : ℂ) * Complex.I) ∂μ.toMeasure

private theorem frequency_integrable (i : Fin d) (n : ℝ)
    (μ : ProbabilityMeasure (Vec d)) :
    Integrable (fun x : Vec d => Complex.exp ((↑(n * x i) : ℂ) * Complex.I)) μ.toMeasure := by
  apply Integrable.of_bound (Continuous.aestronglyMeasurable (by fun_prop)) 1
  exact ae_of_all _ (fun x => by rw [Complex.norm_exp_ofReal_mul_I])

/-- Every coordinate characteristic function has modulus at most one. -/
theorem frequency_norm_le (i : Fin d) (n : ℝ) (μ : ProbabilityMeasure (Vec d)) :
    ‖frequency i n μ‖ ≤ 1 := by
  unfold frequency
  calc
    _ ≤ ∫ x, ‖Complex.exp ((↑(n * x i) : ℂ) * Complex.I)‖ ∂μ.toMeasure :=
      norm_integral_le_integral_norm _
    _ = 1 := by simp only [Complex.norm_exp_ofReal_mul_I, integral_const, probReal_univ, smul_eq_mul, one_mul]

private theorem frequency_re (i : Fin d) (n : ℝ) (μ : ProbabilityMeasure (Vec d)) :
    (frequency i n μ).re = ∫ x, trig i n false x ∂μ.toMeasure := by
  change RCLike.re (frequency i n μ) = _
  rw [frequency, ← integral_re (frequency_integrable i n μ)]
  congr 1
  funext x
  change (Complex.exp ((↑(n * x i) : ℂ) * Complex.I)).re = _
  rw [Complex.exp_ofReal_mul_I_re, trig_apply]
  rfl

private theorem frequency_im (i : Fin d) (n : ℝ) (μ : ProbabilityMeasure (Vec d)) :
    (frequency i n μ).im = ∫ x, trig i n true x ∂μ.toMeasure := by
  change RCLike.im (frequency i n μ) = _
  rw [frequency, ← integral_im (frequency_integrable i n μ)]
  congr 1
  funext x
  change (Complex.exp ((↑(n * x i) : ℂ) * Complex.I)).im = _
  rw [Complex.exp_ofReal_mul_I_im, trig_apply]
  rfl

/-- The real part is the expected cosine of the coordinate. -/
theorem frequency_re_eq (i : Fin d) (n : ℝ) (μ : ProbabilityMeasure (Vec d)) :
    (frequency i n μ).re = ∫ x, Real.cos (n * x i) ∂μ.toMeasure := by
  simp only [frequency_re, trig_apply, Bool.false_eq_true, ite_false]

/-- The imaginary part is the expected sine of the coordinate. -/
theorem frequency_im_eq (i : Fin d) (n : ℝ) (μ : ProbabilityMeasure (Vec d)) :
    (frequency i n μ).im = ∫ x, Real.sin (n * x i) ∂μ.toMeasure := by
  simp only [frequency_im, trig_apply, ite_true]

/-- The cubic detector is the absolute imaginary part of a characteristic-function product. -/
theorem detector_eq (i : Fin d) (μ : ProbabilityMeasure (Vec d)) :
    detector i μ = |(frequency i 2 μ * (conj (frequency i 1 μ)) ^ 2).im| := by
  unfold detector
  rw [pow_two]
  simp only [Complex.mul_im, Complex.mul_re, Complex.conj_re, Complex.conj_im,
    frequency_re, frequency_im, trig_apply, Bool.false_eq_true, ite_false, ite_true]
  congr 1
  ring

/-- The cubic detector is continuous for weak convergence of probability laws. -/
theorem detector_continuous (i : Fin d) : Continuous (detector i) := by
  unfold detector
  have hc (n : ℝ) : Continuous (fun μ : ProbabilityMeasure (Vec d) =>
      ∫ x, Real.cos (n * x i) ∂μ.toMeasure) := by
    simpa only [trig_apply, Bool.false_eq_true, ite_false] using
      ProbabilityMeasure.continuous_integral_boundedContinuousFunction (trig i n false)
  have hs (n : ℝ) : Continuous (fun μ : ProbabilityMeasure (Vec d) =>
      ∫ x, Real.sin (n * x i) ∂μ.toMeasure) := by
    simpa only [trig_apply, ite_true] using
      ProbabilityMeasure.continuous_integral_boundedContinuousFunction (trig i n true)
  exact (((hs 2).mul (((hc 1).pow 2).sub ((hs 1).pow 2))).sub
    (((continuous_const.mul (hc 2)).mul (hc 1)).mul (hs 1))).abs

/-- The absolute cubic detector takes values in the unit interval. -/
theorem detector_mem (i : Fin d) (μ : ProbabilityMeasure (Vec d)) :
    detector i μ ∈ Icc (0 : ℝ) 1 := by
  rw [detector_eq]
  refine ⟨abs_nonneg _, (Complex.abs_im_le_norm _).trans ?_⟩
  rw [norm_mul, norm_pow, Complex.norm_conj]
  calc
    _ ≤ 1 * ‖frequency i 1 μ‖ ^ 2 := mul_le_mul_of_nonneg_right (frequency_norm_le i 2 μ) (by positivity)
    _ ≤ 1 := by simpa only [one_mul] using pow_le_one₀ (norm_nonneg _) (frequency_norm_le i 1 μ) (n := 2)

private theorem frequency_gaussian (i : Fin d) (n : ℝ) (a : Vec d) (S : Mat d)
    (hS : S.PosSemidef) :
    frequency i n (gaussianLaw a S hS) =
      Complex.exp ((↑(n * a i) : ℂ) * Complex.I - ↑(n ^ 2 * S i i) / 2) := by
  let v : HilbertVec d := EuclideanSpace.single i n
  have he (x : HilbertVec d) : inner ℝ x v = n * x i := by
    rw [real_inner_comm, EuclideanSpace.inner_single_left]
    simp
  have hm : frequency i n (gaussianLaw a S hS) =
      charFun (multivariateGaussian (HilbertVec.ofVec a) S) v := by
    unfold frequency
    rw [show (gaussianLaw a S hS).toMeasure =
      (multivariateGaussian (HilbertVec.ofVec a) S).map HilbertVec.toVec from rfl]
    rw [integral_map (PiLp.continuous_ofLp _ _).measurable.aemeasurable
      (Continuous.aestronglyMeasurable (by fun_prop)), charFun_apply]
    congr 1
    funext x
    rw [he]
  rw [hm, charFun_multivariateGaussian hS]
  have hv : inner ℝ v (HilbertVec.ofVec a) = n * a i := by
    rw [real_inner_comm, he]
  have hq : v.ofLp ⬝ᵥ S.mulVec v.ofLp = n ^ 2 * S i i := by
    classical
    simp [v, dotProduct, Matrix.mulVec, EuclideanSpace.single, PiLp.single_apply,
      Finset.sum_ite_eq', mul_ite, ite_mul]
    ring
  rw [hv, hq]

/-- Every Gaussian law, even with singular covariance, has zero detector. -/
theorem detector_gaussian (i : Fin d) (a : Vec d) (S : Mat d)
    (hS : S.PosSemidef) : detector i (gaussianLaw a S hS) = 0 := by
  rw [detector_eq, frequency_gaussian, frequency_gaussian, ← Complex.exp_conj]
  simp only [pow_two]
  rw [← Complex.exp_add, ← Complex.exp_add]
  have he : (↑(2 * a i) : ℂ) * Complex.I - ↑((2 : ℝ) ^ 2 * S i i) / 2 +
      (conj ((↑(1 * a i) : ℂ) * Complex.I - ↑((1 : ℝ) ^ 2 * S i i) / 2) +
      conj ((↑(1 * a i) : ℂ) * Complex.I - ↑((1 : ℝ) ^ 2 * S i i) / 2)) =
      (↑(-3 * S i i) : ℂ) := by
    simp only [map_sub, map_mul, Complex.conj_ofReal, Complex.conj_I, map_div₀,
      map_ofNat, Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_ofNat,
      Complex.ofReal_one, map_one]
    push_cast
    ring_nf
    simp only [map_one]
    ring
  simp only [pow_two] at he
  rw [he, Complex.exp_ofReal_im, abs_zero]

private theorem frequency_sub_le (i : Fin d) (n : ℝ) (hn : 0 ≤ n)
    (μ ν : ProbabilityMeasure (Vec d)) :
    ‖frequency i n μ - frequency i n ν‖ ≤
      Real.sqrt 2 * (1 + n) * boundedLipschitzDist μ ν := by
  have h (sine : Bool) :=
    Fit.fit_boundedLipschitz_test_le_mul μ ν (trig i n sine) hn
      (show 0 < 1 + n by linarith) (add_le_add_left (trig_norm i n sine) n)
      (trig_lip i n hn sine)
  let z := frequency i n μ - frequency i n ν
  let b := (1 + n) * boundedLipschitzDist μ ν
  have hb : 0 ≤ b := mul_nonneg (by linarith) (Fit.fit_boundedLipschitzDist_nonneg μ ν)
  have hr : |z.re| ≤ b := by simpa [z, b, frequency_re] using h false
  have hi : |z.im| ≤ b := by simpa [z, b, frequency_im] using h true
  have hsq : ‖z‖ ^ 2 ≤ 2 * b ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    have hr' := pow_le_pow_left₀ (abs_nonneg _) hr 2
    have hi' := pow_le_pow_left₀ (abs_nonneg _) hi 2
    rw [sq_abs] at hr' hi'
    nlinarith
  have hs : ‖z‖ ≤ Real.sqrt 2 * b := by
    have hh : (Real.sqrt 2 * b) ^ 2 = 2 * b ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num)]
    exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) hb)).1 (hh.symm ▸ hsq)
  simpa only [z, b, mul_assoc] using hs

private theorem cubic_sub_le (a b c e : ℂ)
    (ha : ‖a‖ ≤ 1) (hc : ‖c‖ ≤ 1) (he : ‖e‖ ≤ 1) :
    ‖b * (conj a) ^ 2 - e * (conj c) ^ 2‖ ≤ ‖b - e‖ + 2 * ‖a - c‖ := by
  have h₁ : ‖(b - e) * (conj a) ^ 2‖ ≤ ‖b - e‖ := by
    rw [norm_mul, norm_pow, Complex.norm_conj]
    exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) ha)
  have h₂ : ‖e * ((conj a - conj c) * (conj a + conj c))‖ ≤ 2 * ‖a - c‖ := by
    rw [norm_mul, norm_mul, ← map_sub, Complex.norm_conj]
    calc
      _ ≤ 1 * (‖a - c‖ * (‖conj a‖ + ‖conj c‖)) :=
        mul_le_mul he (mul_le_mul_of_nonneg_left (norm_add_le _ _) (norm_nonneg _))
          (by positivity) (by norm_num)
      _ ≤ _ := by
        rw [one_mul, Complex.norm_conj, Complex.norm_conj, mul_comm 2]
        exact mul_le_mul_of_nonneg_left (by linarith) (norm_nonneg _)
  rw [show b * (conj a) ^ 2 - e * (conj c) ^ 2 =
      (b - e) * (conj a) ^ 2 + e * ((conj a - conj c) * (conj a + conj c)) by ring]
  exact (norm_add_le _ _).trans (add_le_add h₁ h₂)

/-- The magnitude of the detector is controlled by ten times the distance to the Gaussian class. -/
theorem detector_fit_le (i : Fin d) (μ : ProbabilityMeasure (Vec d)) :
    detector i μ ≤ 10 * gaussianFitDistance μ := by
  have hgauss (a : Vec d) (S : Mat d) (hS : S.PosSemidef) :
      detector i μ ≤ 10 * boundedLipschitzDist μ (gaussianLaw a S hS) := by
    let ν := gaussianLaw a S hS
    have hz : (frequency i 2 ν * (conj (frequency i 1 ν)) ^ 2).im = 0 := by
      have hh := detector_gaussian i a S hS
      rw [detector_eq, abs_eq_zero] at hh
      exact hh
    rw [detector_eq, ← sub_zero ((frequency i 2 μ * (conj (frequency i 1 μ)) ^ 2).im), ← hz,
      ← Complex.sub_im]
    calc
      _ ≤ ‖frequency i 2 μ * (conj (frequency i 1 μ)) ^ 2 -
          frequency i 2 ν * (conj (frequency i 1 ν)) ^ 2‖ := Complex.abs_im_le_norm _
      _ ≤ ‖frequency i 2 μ - frequency i 2 ν‖ +
          2 * ‖frequency i 1 μ - frequency i 1 ν‖ :=
        cubic_sub_le _ _ _ _ (frequency_norm_le ..) (frequency_norm_le ..)
          (frequency_norm_le ..)
      _ ≤ _ := by
        have h1 := frequency_sub_le i 1 (by norm_num) μ ν
        have h2 := frequency_sub_le i 2 (by norm_num) μ ν
        have hs : Real.sqrt 2 ≤ 10 / 7 := by
          apply (Real.sqrt_le_iff).2
          constructor <;> norm_num
        have hnn := Fit.fit_boundedLipschitzDist_nonneg μ ν
        change _ ≤ 10 * boundedLipschitzDist μ ν
        nlinarith [mul_le_mul_of_nonneg_right hs hnn]
  unfold gaussianFitDistance
  have hn : {v : ℝ | ∃ (a : Vec d) (S : Mat d) (hS : S.PosSemidef),
      v = boundedLipschitzDist μ (gaussianLaw a S hS)}.Nonempty :=
    ⟨_, 0, Matrix.diagonal (fun _ => 2), Matrix.PosSemidef.diagonal (fun _ => by norm_num), rfl⟩
  have h := le_csInf hn (a := detector i μ / 10) (by
    rintro _ ⟨a, S, hS, rfl⟩
    exact (div_le_iff₀ (by norm_num)).2 (by linarith [hgauss a S hS]))
  linarith

/-- Translating the probability law only multiplies the characteristic
function by the corresponding phase. -/
theorem frequency_translate (i : Fin d) (n : ℝ)
    (μ : ProbabilityMeasure (Vec d)) (x : Vec d) :
    frequency i n (μ.map (fun y => y + x)) =
      Complex.exp ((↑(n * x i) : ℂ) * Complex.I) * frequency i n μ := by
  unfold frequency
  rw [ProbabilityMeasure.toMeasure_map, integral_map
    (show Measurable (fun y : Vec d => y + x) from by fun_prop).aemeasurable
    (Continuous.aestronglyMeasurable (by fun_prop)), ← integral_const_mul]
  congr 1
  funext y
  rw [← Complex.exp_add]
  congr 1
  change (↑(n * (y i + x i)) : ℂ) * Complex.I = _
  push_cast
  ring

/-- Translations leave the cubic detector invariant. -/
theorem detector_translate (i : Fin d) (μ : ProbabilityMeasure (Vec d)) (x : Vec d) :
    detector i (μ.map (fun y => y + x)) = detector i μ := by
  rw [detector_eq, detector_eq, frequency_translate, frequency_translate, map_mul, mul_pow]
  have he : Complex.exp ((↑(2 * x i) : ℂ) * Complex.I) *
      (conj (Complex.exp ((↑(1 * x i) : ℂ) * Complex.I))) ^ 2 = 1 := by
    rw [← Complex.exp_conj, pow_two, ← Complex.exp_add, ← Complex.exp_add]
    have hz : (↑(2 * x i) : ℂ) * Complex.I +
        (conj ((↑(1 * x i) : ℂ) * Complex.I) +
         conj ((↑(1 * x i) : ℂ) * Complex.I)) = 0 := by
      simp only [map_mul, Complex.conj_ofReal, Complex.conj_I, Complex.ofReal_mul,
        Complex.ofReal_ofNat, one_mul]
      ring
    rw [hz, Complex.exp_zero]
  rw [show Complex.exp ((↑(2 * x i) : ℂ) * Complex.I) * frequency i 2 μ *
      ((conj (Complex.exp ((↑(1 * x i) : ℂ) * Complex.I))) ^ 2 *
        (conj (frequency i 1 μ)) ^ 2) =
      (Complex.exp ((↑(2 * x i) : ℂ) * Complex.I) *
        (conj (Complex.exp ((↑(1 * x i) : ℂ) * Complex.I))) ^ 2) *
        (frequency i 2 μ * (conj (frequency i 1 μ)) ^ 2) by ring, he, one_mul]

end

end SpontaneousStochasticity.Sharp.Flip
