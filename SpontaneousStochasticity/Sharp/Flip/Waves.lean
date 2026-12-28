module

public import SpontaneousStochasticity.Sharp.Interfaces
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-! # Plane waves under the whole-space heat average -/

public section

namespace SpontaneousStochasticity.Sharp.Flip

open Homogenization MeasureTheory ProbabilityTheory

noncomputable section

variable {d : ℕ}

/-- The real plane wave in the selected coordinate, with frequency `ω`. -/
@[expose] def cosineWave (i : Fin d) (ω : ℝ) (x : Vec d) : ℝ := Real.cos (ω * x i)

/-- The imaginary plane wave in the selected coordinate, with frequency `ω`. -/
@[expose] def sineWave (i : Fin d) (ω : ℝ) (x : Vec d) : ℝ := Real.sin (ω * x i)

private def coord (i : Fin d) (ω : ℝ) : Vec d →L[ℝ] ℝ :=
  ω • ContinuousLinearMap.proj i

private theorem coord_norm (i : Fin d) (ω : ℝ) : ‖coord i ω‖ ≤ |ω| := by
  apply ContinuousLinearMap.opNorm_le_bound _ (abs_nonneg _)
  intro x
  change |ω * x i| ≤ |ω| * ‖x‖
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (norm_le_pi_norm x i) (abs_nonneg _)

private theorem plane_deriv_bound (i : Fin d) (ω : ℝ) (f : ℝ → ℝ)
    (hf : ContDiff ℝ (⊤ : ℕ∞) f)
    (hder : ∀ n : ℕ, ∀ x, |iteratedDeriv n f x| ≤ 1) (n : ℕ) (x : Vec d) :
    ‖iteratedFDeriv ℝ n (fun x => f (ω * x i)) x‖ ≤ |ω| ^ n := by
  let c := coord i ω
  change ‖iteratedFDeriv ℝ n (f ∘ c) x‖ ≤ _
  rw [c.iteratedFDeriv_comp_right (hf.of_le (by exact_mod_cast le_top : (n : WithTop ℕ∞) ≤ (⊤ : ℕ∞))) x (i := n) le_rfl]
  calc
    _ ≤ ‖iteratedFDeriv ℝ n f (c x)‖ * ∏ _j : Fin n, ‖c‖ :=
      ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _
    _ ≤ _ := by
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin,
        norm_iteratedFDeriv_eq_norm_iteratedDeriv, Real.norm_eq_abs]
      calc
        _ ≤ 1 * |ω| ^ n := mul_le_mul (hder _ _) (pow_le_pow_left₀ (norm_nonneg _) (coord_norm _ _) _)
          (by positivity) (by norm_num)
        _ = _ := one_mul _

/-- All positive derivatives of the cosine wave are bounded by powers of
its frequency, in the tuple operator norm. -/
theorem cosine_deriv_bound (i : Fin d) (ω : ℝ) (n : ℕ) (x : Vec d) :
    ‖iteratedFDeriv ℝ n (cosineWave i ω) x‖ ≤ |ω| ^ n :=
  plane_deriv_bound i ω Real.cos Real.contDiff_cos Real.abs_iteratedDeriv_cos_le_one n x

/-- The same derivative estimate holds for the sine wave. -/
theorem sine_deriv_bound (i : Fin d) (ω : ℝ) (n : ℕ) (x : Vec d) :
    ‖iteratedFDeriv ℝ n (sineWave i ω) x‖ ≤ |ω| ^ n :=
  plane_deriv_bound i ω Real.sin Real.contDiff_sin Real.abs_iteratedDeriv_sin_le_one n x

/-- The four derivative budgets are uniform for the frequencies and heat
lengths involved in the two-frequency detector. -/
theorem plane_scaledDerivatives (i : Fin d) {ω r : ℝ}
    (hω : |ω| ≤ 2) (hr : 0 ≤ r) (hr' : r ≤ 3) :
    scaledDerivatives r 1296 (cosineWave i ω) ∧
      scaledDerivatives r 1296 (sineWave i ω) := by
  have hb (n : ℕ) (hn : n ≤ 4) : r ^ n * |ω| ^ n ≤ 1296 := by
    rw [← mul_pow]
    calc
      _ ≤ (6 : ℝ) ^ n := pow_le_pow_left₀ (by positivity)
        (by nlinarith [mul_le_mul hr' hω (abs_nonneg ω) (by norm_num : (0 : ℝ) ≤ 3)]) _
      _ ≤ 6 ^ 4 := pow_le_pow_right₀ (by norm_num) hn
      _ = _ := by norm_num
  constructor
  · refine ⟨by unfold cosineWave; fun_prop, fun n _ hn x => ?_⟩
    exact (mul_le_mul_of_nonneg_left (cosine_deriv_bound i ω n x) (by positivity)).trans (hb n hn)
  · refine ⟨by unfold sineWave; fun_prop, fun n _ hn x => ?_⟩
    exact (mul_le_mul_of_nonneg_left (sine_deriv_bound i ω n x) (by positivity)).trans (hb n hn)

private theorem gaussian_coord (s : ℝ) (i : Fin d) :
    (Measure.pi (fun _ : Fin d => gaussianReal 0 (2 * s.toNNReal))).map (Function.eval i) =
      gaussianReal 0 (2 * s.toNNReal) := by
  rw [Measure.pi_map_eval]
  simp

private theorem complex_wave_heat (i : Fin d) (ω s : ℝ) (hs : 0 ≤ s) (x : Vec d) :
    (∫ y : Vec d, Complex.exp ((↑(ω * (x + y) i) : ℂ) * Complex.I)
      ∂Measure.pi (fun _ : Fin d => gaussianReal 0 (2 * s.toNNReal))) =
      Complex.exp (↑(-s * ω ^ 2) : ℂ) * Complex.exp ((↑(ω * x i) : ℂ) * Complex.I) := by
  have he (y : Vec d) : Complex.exp ((↑(ω * (x + y) i) : ℂ) * Complex.I) =
      Complex.exp ((↑(ω * x i) : ℂ) * Complex.I) *
        Complex.exp ((↑(ω * y i) : ℂ) * Complex.I) := by
    rw [← Complex.exp_add]
    congr 1
    change (↑(ω * (x i + y i)) : ℂ) * Complex.I = _
    push_cast
    ring
  simp_rw [he, integral_const_mul]
  have hm : (∫ y : Vec d, Complex.exp ((↑(ω * y i) : ℂ) * Complex.I)
      ∂Measure.pi (fun _ : Fin d => gaussianReal 0 (2 * s.toNNReal))) =
      charFun (gaussianReal 0 (2 * s.toNNReal)) ω := by
    conv_rhs => rw [← gaussian_coord s i, charFun_apply_real, integral_map
      (measurable_pi_apply i).aemeasurable (Continuous.aestronglyMeasurable (by fun_prop))]
    congr 1
    funext y
    push_cast
    rfl
  rw [hm, charFun_gaussianReal]
  have h : (↑ω : ℂ) * ↑(0 : ℝ) * Complex.I -
      ↑↑(2 * s.toNNReal) * (↑ω : ℂ) ^ 2 / 2 = ↑(-s * ω ^ 2) := by
    have hc : ((2 * s.toNNReal : NNReal) : ℝ) = 2 * s := by
      simp [Real.coe_toNNReal _ hs]
    rw [hc]
    push_cast
    ring
  rw [h, mul_comm]

private theorem complex_wave_integrable (i : Fin d) (ω s : ℝ) (x : Vec d) :
    Integrable (fun y : Vec d => Complex.exp ((↑(ω * (x + y) i) : ℂ) * Complex.I))
      (Measure.pi (fun _ : Fin d => gaussianReal 0 (2 * s.toNNReal))) := by
  apply Integrable.of_bound (Continuous.aestronglyMeasurable (by fun_prop)) 1
  exact ae_of_all _ (fun y => by rw [Complex.norm_exp_ofReal_mul_I])

/-- Heat acts on the cosine wave by the usual real exponential multiplier. -/
theorem heat_cosineWave (i : Fin d) (ω s : ℝ) (hs : 0 ≤ s) (x : Vec d) :
    heat s (cosineWave i ω) x = Real.exp (-s * ω ^ 2) * cosineWave i ω x := by
  have he := congrArg Complex.re (complex_wave_heat i ω s hs x)
  change @RCLike.re ℂ _ _ = _ at he
  rw [← integral_re (complex_wave_integrable i ω s x)] at he
  change (∫ y : Vec d, (Complex.exp ((↑(ω * (x + y) i) : ℂ) * Complex.I)).re
    ∂Measure.pi (fun _ : Fin d => gaussianReal 0 (2 * s.toNNReal))) = _ at he
  simp only [Complex.exp_ofReal_mul_I_re, Complex.mul_re, Complex.exp_ofReal_re,
    Complex.exp_ofReal_im, zero_mul, sub_zero] at he
  exact he

/-- Heat acts on the sine wave by the same multiplier, including time zero. -/
theorem heat_sineWave (i : Fin d) (ω s : ℝ) (hs : 0 ≤ s) (x : Vec d) :
    heat s (sineWave i ω) x = Real.exp (-s * ω ^ 2) * sineWave i ω x := by
  have he := congrArg Complex.im (complex_wave_heat i ω s hs x)
  change @RCLike.im ℂ _ _ = _ at he
  rw [← integral_im (complex_wave_integrable i ω s x)] at he
  change (∫ y : Vec d, (Complex.exp ((↑(ω * (x + y) i) : ℂ) * Complex.I)).im
    ∂Measure.pi (fun _ : Fin d => gaussianReal 0 (2 * s.toNNReal))) = _ at he
  simp only [Complex.exp_ofReal_mul_I_im, Complex.mul_im, Complex.exp_ofReal_re,
    Complex.exp_ofReal_im, zero_mul, add_zero] at he
  exact he

/-- The spatial derivative of a cosine heat wave is its sine wave times
the negative frequency and the heat multiplier. -/
theorem gradient_heat_cosineWave (i : Fin d) (ω s : ℝ) (hs : 0 ≤ s)
    (x : Vec d) (k : Fin d) :
    euclideanGradient (heat s (cosineWave i ω)) x k =
      if k = i then -ω * Real.exp (-s * ω ^ 2) * sineWave i ω x else 0 := by
  have he : heat s (cosineWave i ω) = fun x => Real.exp (-s * ω^2) * cosineWave i ω x :=
    funext (heat_cosineWave i ω s hs)
  rw [he]
  have hc : HasFDerivAt (cosineWave i ω) ((-Real.sin (ω*x i)) • coord i ω) x := by
    exact (Real.hasDerivAt_cos (ω*x i)).comp_hasFDerivAt x (coord i ω).hasFDerivAt
  have hd := hc.const_mul (Real.exp (-s * ω^2))
  unfold euclideanGradient euclideanCoordDeriv
  rw [hd.fderiv]
  simp only [smul_apply, smul_eq_mul, coord, ContinuousLinearMap.proj_apply,
    sineWave, basisVec, Pi.single_apply]
  by_cases hk : k = i
  · simp [hk]
    ring
  · simp [hk,Ne.symm hk]

/-- The spatial derivative of a sine heat wave is its cosine wave times
the frequency and the heat multiplier. -/
theorem gradient_heat_sineWave (i : Fin d) (ω s : ℝ) (hs : 0 ≤ s)
    (x : Vec d) (k : Fin d) :
    euclideanGradient (heat s (sineWave i ω)) x k =
      if k = i then ω * Real.exp (-s * ω ^ 2) * cosineWave i ω x else 0 := by
  have he : heat s (sineWave i ω) = fun x => Real.exp (-s * ω^2) * sineWave i ω x :=
    funext (heat_sineWave i ω s hs)
  rw [he]
  have hc : HasFDerivAt (sineWave i ω) (Real.cos (ω*x i) • coord i ω) x := by
    exact (Real.hasDerivAt_sin (ω*x i)).comp_hasFDerivAt x (coord i ω).hasFDerivAt
  have hd := hc.const_mul (Real.exp (-s * ω^2))
  unfold euclideanGradient euclideanCoordDeriv
  rw [hd.fderiv]
  simp only [smul_apply, smul_eq_mul, coord, ContinuousLinearMap.proj_apply,
    cosineWave, basisVec, Pi.single_apply]
  by_cases hk : k = i
  · simp [hk]
    ring
  · simp [hk,Ne.symm hk]

end

end SpontaneousStochasticity.Sharp.Flip
