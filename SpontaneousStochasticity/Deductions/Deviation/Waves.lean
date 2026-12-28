module

public import SpontaneousStochasticity.Deductions.Deviation.Cubic
import SpontaneousStochasticity.Fit.Measurability
import Homogenization.Sobolev.Fractional.ContinuousInterpolation.UnitCubeGeometry
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-! # Cosine and sine tests at the two frequencies -/

@[expose] public section

namespace SpontaneousStochasticity.Deductions.Deviation

open Homogenization MarkovProcess MeasureTheory Set Gauss Viscous Sharp Sharp.Flip PathResults
open scoped ENNReal NNReal ComplexConjugate

noncomputable section

variable {d : ℕ} {γ cstar : ℝ}

open ProbabilityTheory
open scoped BoundedContinuousFunction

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

def wave (i : Fin d) (n : ℝ) (μ : ProbabilityMeasure (Vec d)) : ℂ :=
  ∫ x, Complex.exp ((↑(n * x i) : ℂ) * Complex.I) ∂μ.toMeasure

theorem wave_integrable (i : Fin d) (n : ℝ)
    (μ : ProbabilityMeasure (Vec d)) :
    Integrable (fun x : Vec d => Complex.exp ((↑(n * x i) : ℂ) * Complex.I)) μ.toMeasure := by
  apply Integrable.of_bound (Continuous.aestronglyMeasurable (by fun_prop)) 1
  exact ae_of_all _ (fun x => by rw [Complex.norm_exp_ofReal_mul_I])

/-- Every coordinate characteristic function has modulus at most one. -/
theorem wave_norm_le (i : Fin d) (n : ℝ) (μ : ProbabilityMeasure (Vec d)) :
    ‖wave i n μ‖ ≤ 1 := by
  unfold wave
  calc
    _ ≤ ∫ x, ‖Complex.exp ((↑(n * x i) : ℂ) * Complex.I)‖ ∂μ.toMeasure :=
      norm_integral_le_integral_norm _
    _ = 1 := by simp only [Complex.norm_exp_ofReal_mul_I, integral_const, probReal_univ, smul_eq_mul, one_mul]

private theorem wave_re (i : Fin d) (n : ℝ) (μ : ProbabilityMeasure (Vec d)) :
    (wave i n μ).re = ∫ x, trig i n false x ∂μ.toMeasure := by
  change RCLike.re (wave i n μ) = _
  rw [wave, ← integral_re (wave_integrable i n μ)]
  congr 1
  funext x
  change (Complex.exp ((↑(n * x i) : ℂ) * Complex.I)).re = _
  rw [Complex.exp_ofReal_mul_I_re, trig_apply]
  rfl

private theorem wave_im (i : Fin d) (n : ℝ) (μ : ProbabilityMeasure (Vec d)) :
    (wave i n μ).im = ∫ x, trig i n true x ∂μ.toMeasure := by
  change RCLike.im (wave i n μ) = _
  rw [wave, ← integral_im (wave_integrable i n μ)]
  congr 1
  funext x
  change (Complex.exp ((↑(n * x i) : ℂ) * Complex.I)).im = _
  rw [Complex.exp_ofReal_mul_I_im, trig_apply]
  rfl

private theorem frequency_gaussian (i : Fin d) (n : ℝ) (a : Vec d) (S : Mat d)
    (hS : S.PosSemidef) :
    wave i n (gaussianLaw a S hS) =
      Complex.exp ((↑(n * a i) : ℂ) * Complex.I - ↑(n ^ 2 * S i i) / 2) := by
  let v : HilbertVec d := EuclideanSpace.single i n
  have he (x : HilbertVec d) : inner ℝ x v = n * x i := by
    rw [real_inner_comm, EuclideanSpace.inner_single_left]
    simp
  have hm : wave i n (gaussianLaw a S hS) =
      charFun (multivariateGaussian (HilbertVec.ofVec a) S) v := by
    unfold wave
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

private theorem frequency_sub_le (i : Fin d) (n : ℝ) (hn : 0 ≤ n)
    (μ ν : ProbabilityMeasure (Vec d)) :
    ‖wave i n μ - wave i n ν‖ ≤
      Real.sqrt 2 * (1 + n) * boundedLipschitzDist μ ν := by
  have h (sine : Bool) :=
    Fit.fit_boundedLipschitz_test_le_mul μ ν (trig i n sine) hn
      (show 0 < 1 + n by linarith) (add_le_add_left (trig_norm i n sine) n)
      (trig_lip i n hn sine)
  let z := wave i n μ - wave i n ν
  let b := (1 + n) * boundedLipschitzDist μ ν
  have hb : 0 ≤ b := mul_nonneg (by linarith) (Fit.fit_boundedLipschitzDist_nonneg μ ν)
  have hr : |z.re| ≤ b := by simpa [z, b, wave_re] using h false
  have hi : |z.im| ≤ b := by simpa [z, b, wave_im] using h true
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

/-- Both components of the characteristic value are controlled by the
bounded Lipschitz estimate of Proposition 2.10. -/
theorem wave_close (i : Fin d) {n : ℝ} (hn : n ∈ ({1, 2} : Set ℝ))
    (μ : ProbabilityMeasure (Vec d)) :
    ‖wave i n μ - (Real.exp (-(n^2)) : ℂ)‖ ≤
      6 * boundedLipschitzDist μ (normal d) := by
  have he : wave i n (normal d) = (Real.exp (-(n^2)) : ℂ) := by
    rw [normal, frequency_gaussian, Complex.ofReal_exp]
    simp
  rw [← he]
  refine (frequency_sub_le i n ?_ μ (normal d)).trans
    (mul_le_mul_of_nonneg_right ?_ (Fit.fit_boundedLipschitzDist_nonneg _ _))
  · simp only [mem_insert_iff, mem_singleton_iff] at hn
    rcases hn with rfl | rfl <;> norm_num
  · have hs : Real.sqrt 2 ≤ 2 := by norm_num [Real.sqrt_le_iff]
    simp only [mem_insert_iff, mem_singleton_iff] at hn
    rcases hn with rfl | rfl <;> linarith

/-- The absolute signed cubic agrees with the bounded continuous detector. -/
theorem wave_detector (i : Fin d) (μ : ProbabilityMeasure (Vec d)) :
    detector i μ = |cubic (wave i 1 μ) (wave i 2 μ)| := by
  unfold detector cubic
  rw [pow_two]
  simp only [Complex.mul_im, Complex.mul_re, Complex.conj_re, Complex.conj_im,
    wave_re, wave_im, trig_apply, Bool.false_eq_true, ite_false, ite_true]
  congr 1
  ring

end
end SpontaneousStochasticity.Deductions.Deviation
