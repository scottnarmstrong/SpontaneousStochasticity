module

import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Integral.IntervalIntegral.DerivIntegrable

/-!
# Sharp one-dimensional inequality with matching endpoints

Ported from elliptic_regularity@1e29da02bcc6e3c2359a5b8e0559e76d02ec4002: EllipticRegularity/Ch4/Planar/WirtingerCoeff.lean
Ported from elliptic_regularity@1e29da02bcc6e3c2359a5b8e0559e76d02ec4002: EllipticRegularity/Ch4/Planar/Wirtinger.lean

Only the endpoint identity is needed in the integration by parts.
-/

public section

namespace SpontaneousStochasticity.Cellpair

open MeasureTheory

/-- The interval `[0, 2π]` as `a < b`. -/
private theorem zero_lt_two_pi' : (0 : ℝ) < 2 * Real.pi := by positivity

/-- Fourier coefficient of a real function via cosine and sine integrals. -/
private theorem fourierCoeffOn_ofReal {g : ℝ → ℝ}
    (hg : IntervalIntegrable g volume 0 (2 * Real.pi)) (n : ℤ) :
    fourierCoeffOn zero_lt_two_pi' (fun x => (g x : ℂ)) n =
      (((1 / (2 * Real.pi) : ℝ) : ℂ)) *
        (((∫ x in (0 : ℝ)..(2 * Real.pi), Real.cos (n * x) * g x : ℝ) : ℂ) -
          Complex.I * ((∫ x in (0 : ℝ)..(2 * Real.pi), Real.sin (n * x) * g x : ℝ) : ℂ)) := by
  rw [fourierCoeffOn_eq_integral _ _ zero_lt_two_pi']
  have hc : IntervalIntegrable (fun x => Real.cos (n * x) * g x) volume 0 (2 * Real.pi) :=
    hg.continuousOn_mul (by fun_prop)
  have hs : IntervalIntegrable (fun x => Real.sin (n * x) * g x) volume 0 (2 * Real.pi) :=
    hg.continuousOn_mul (by fun_prop)
  have hpt : ∀ x : ℝ, fourier (-n) (x : AddCircle (2 * Real.pi - 0)) • (g x : ℂ) =
      ((Real.cos (n * x) * g x : ℝ) : ℂ) - Complex.I * ((Real.sin (n * x) * g x : ℝ) : ℂ) := by
    intro x
    rw [fourier_coe_apply, smul_eq_mul]
    have : (2 * Real.pi - 0 : ℝ) ≠ 0 := ne_of_gt (by linarith [Real.pi_pos])
    have h2 : (2 * ↑Real.pi * Complex.I * ((-n : ℤ) : ℂ) * (x : ℂ) / ((2 * Real.pi - 0 : ℝ) : ℂ)) =
        -((n * x : ℝ) : ℂ) * Complex.I := by
      push_cast
      field_simp
      ring
    rw [h2, Complex.exp_mul_I]
    push_cast
    simp only [Complex.cos_neg, Complex.sin_neg]
    ring
  simp_rw [hpt]
  have hcC : IntervalIntegrable (fun x => ((Real.cos (n * x) * g x : ℝ) : ℂ)) volume 0
      (2 * Real.pi) := ⟨hc.1.ofReal, hc.2.ofReal⟩
  have hsC : IntervalIntegrable (fun x => ((Real.sin (n * x) * g x : ℝ) : ℂ)) volume 0
      (2 * Real.pi) := ⟨hs.1.ofReal, hs.2.ofReal⟩
  rw [intervalIntegral.integral_sub hcC (hsC.const_mul _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_ofReal,
    intervalIntegral.integral_ofReal]
  simp only [sub_zero, Complex.real_smul]

/-- Squared norm of the Fourier coefficient of a real function. -/
private theorem norm_sq_fourierCoeffOn_ofReal {g : ℝ → ℝ}
    (hg : IntervalIntegrable g volume 0 (2 * Real.pi)) (n : ℤ) :
    ‖fourierCoeffOn zero_lt_two_pi' (fun x => (g x : ℂ)) n‖ ^ 2 =
      (1 / (2 * Real.pi)) ^ 2 *
        ((∫ x in (0 : ℝ)..(2 * Real.pi), Real.cos (n * x) * g x) ^ 2 +
          (∫ x in (0 : ℝ)..(2 * Real.pi), Real.sin (n * x) * g x) ^ 2) := by
  rw [fourierCoeffOn_ofReal hg n, Complex.sq_norm, Complex.normSq_apply]
  simp
  ring

/-- Integration by parts against `cos (n θ)`. -/
private theorem integral_cos_mul_deriv {w : ℝ → ℝ}
    (hper : w (2 * Real.pi) = w 0)
    (hac : AbsolutelyContinuousOnInterval w 0 (2 * Real.pi)) (n : ℤ) :
    ∫ x in (0 : ℝ)..(2 * Real.pi), Real.cos (n * x) * deriv w x =
      n * ∫ x in (0 : ℝ)..(2 * Real.pi), Real.sin (n * x) * w x := by
  have hcos : AbsolutelyContinuousOnInterval (fun x : ℝ => Real.cos (n * x)) 0 (2 * Real.pi) := by
    apply ContDiffOn.absolutelyContinuousOnInterval
    exact (show ContDiff ℝ 1 (fun x : ℝ => Real.cos (n * x)) from Real.contDiff_cos.comp (contDiff_const.mul contDiff_id)).contDiffOn
  have := hcos.integral_mul_deriv_eq_deriv_mul hac
  rw [this]
  have hd : deriv (fun x : ℝ => Real.cos (n * x)) = fun x => -(n * Real.sin (n * x)) := by
    funext x
    have h : HasDerivAt (fun x : ℝ => Real.cos (n * x)) (-Real.sin (n * x) * n) x := by
      have h0 : HasDerivAt (fun x : ℝ => (n : ℝ) * x) n x := by
        simpa using (hasDerivAt_id x).const_mul (n : ℝ)
      exact h0.cos
    rw [h.deriv]; ring
  rw [hd]
  have h0 : w (2 * Real.pi) = w 0 := hper
  have hc : Real.cos (n * (2 * Real.pi)) = 1 := by
    rw [show (n : ℝ) * (2 * Real.pi) = n * (2 * Real.pi) from rfl]
    exact Real.cos_int_mul_two_pi n
  simp only [hc, h0, mul_zero, Real.cos_zero]
  rw [← intervalIntegral.integral_const_mul]
  simp only [neg_mul, intervalIntegral.integral_neg]
  have : ∀ x : ℝ, (n : ℝ) * Real.sin (n * x) * w x = n * (Real.sin (n * x) * w x) := fun x => by ring
  simp_rw [this]
  rw [intervalIntegral.integral_const_mul]
  ring

/-- Integration by parts against `sin (n θ)`. -/
private theorem integral_sin_mul_deriv {w : ℝ → ℝ}
    (hac : AbsolutelyContinuousOnInterval w 0 (2 * Real.pi)) (n : ℤ) :
    ∫ x in (0 : ℝ)..(2 * Real.pi), Real.sin (n * x) * deriv w x =
      -(n * ∫ x in (0 : ℝ)..(2 * Real.pi), Real.cos (n * x) * w x) := by
  have hsin : AbsolutelyContinuousOnInterval (fun x : ℝ => Real.sin (n * x)) 0 (2 * Real.pi) := by
    apply ContDiffOn.absolutelyContinuousOnInterval
    exact (show ContDiff ℝ 1 (fun x : ℝ => Real.sin (n * x)) from Real.contDiff_sin.comp (contDiff_const.mul contDiff_id)).contDiffOn
  have := hsin.integral_mul_deriv_eq_deriv_mul hac
  rw [this]
  have hd : deriv (fun x : ℝ => Real.sin (n * x)) = fun x => n * Real.cos (n * x) := by
    funext x
    have h : HasDerivAt (fun x : ℝ => Real.sin (n * x)) (Real.cos (n * x) * n) x := by
      have h0 : HasDerivAt (fun x : ℝ => (n : ℝ) * x) n x := by
        simpa using (hasDerivAt_id x).const_mul (n : ℝ)
      exact h0.sin
    rw [h.deriv]; ring
  rw [hd]
  have hs : Real.sin (n * (2 * Real.pi)) = 0 := by simpa using Real.sin_periodic.int_mul n 0
  simp only [hs, mul_zero, Real.sin_zero, zero_mul, sub_zero]
  have : ∀ x : ℝ, (n : ℝ) * Real.cos (n * x) * w x = n * (Real.cos (n * x) * w x) := fun x => by ring
  simp_rw [this]
  rw [intervalIntegral.integral_const_mul]
  ring

/-- The Fourier coefficients of `w'` are `n²` times those of `w`, in norm. -/
private theorem norm_sq_fourierCoeffOn_deriv {w : ℝ → ℝ}
    (hper : w (2 * Real.pi) = w 0)
    (hac : AbsolutelyContinuousOnInterval w 0 (2 * Real.pi)) (n : ℤ) :
    ‖fourierCoeffOn zero_lt_two_pi' (fun x => ((deriv w x : ℝ) : ℂ)) n‖ ^ 2 =
      (n : ℝ) ^ 2 * ‖fourierCoeffOn zero_lt_two_pi' (fun x => (w x : ℂ)) n‖ ^ 2 := by
  rw [norm_sq_fourierCoeffOn_ofReal hac.intervalIntegrable_deriv,
    norm_sq_fourierCoeffOn_ofReal (hac.continuousOn.intervalIntegrable),
    integral_cos_mul_deriv hper hac, integral_sin_mul_deriv hac]
  ring

/-- Wirtinger inequality (Lemma 4.23), in the exact form of the statement `wirtinger_inequality`. -/
theorem cellpair_wirtinger_of_endpoints_eq (w : ℝ → ℝ)
    (hper : w (2 * Real.pi) = w 0)
    (hac : AbsolutelyContinuousOnInterval w 0 (2 * Real.pi))
    (hderiv : MemLp (deriv w) 2 (volume.restrict (Set.Icc 0 (2 * Real.pi)))) :
    ∫ θ in (0 : ℝ)..(2 * Real.pi),
        (w θ - (1 / (2 * Real.pi)) * ∫ t in (0 : ℝ)..(2 * Real.pi), w t) ^ 2 ≤
      ∫ θ in (0 : ℝ)..(2 * Real.pi), (deriv w θ) ^ 2 := by
  have hab := zero_lt_two_pi'
  have hpi : 0 < Real.pi := Real.pi_pos
  have hcont : ContinuousOn w (Set.Icc 0 (2 * Real.pi)) := by
    simpa [Set.uIcc_of_le hab.le] using hac.continuousOn
  -- the function is in L² on the period
  have hwL2 : MemLp w 2 (volume.restrict (Set.Ioc 0 (2 * Real.pi))) := by
    obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont
    have hm : AEStronglyMeasurable w (volume.restrict (Set.Ioc 0 (2 * Real.pi))) :=
      (hcont.aestronglyMeasurable measurableSet_Icc).mono_measure
        (Measure.restrict_mono Set.Ioc_subset_Icc_self le_rfl)
    refine MemLp.of_bound hm C ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    exact hC x (Set.Ioc_subset_Icc_self hx)
  have hdL2 : MemLp (deriv w) 2 (volume.restrict (Set.Ioc 0 (2 * Real.pi))) :=
    hderiv.mono_measure (Measure.restrict_mono Set.Ioc_subset_Icc_self le_rfl)
  have hwC : MemLp (fun x => (w x : ℂ)) 2 (volume.restrict (Set.Ioc 0 (2 * Real.pi))) :=
    hwL2.ofReal
  have hdC : MemLp (fun x => ((deriv w x : ℝ) : ℂ)) 2
      (volume.restrict (Set.Ioc 0 (2 * Real.pi))) := hdL2.ofReal
  have hPw := hasSum_sq_fourierCoeffOn hab hwC
  have hPd := hasSum_sq_fourierCoeffOn hab hdC
  have hnorm : ∀ g : ℝ → ℝ, (fun x => ‖(g x : ℂ)‖ ^ 2) = fun x => g x ^ 2 := by
    intro g; funext x; rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
  simp only [hnorm, sub_zero] at hPw hPd
  -- zeroth coefficient
  have hc0 : ‖fourierCoeffOn hab (fun x => (w x : ℂ)) 0‖ ^ 2 =
      ((1 / (2 * Real.pi)) * ∫ t in (0 : ℝ)..(2 * Real.pi), w t) ^ 2 := by
    rw [norm_sq_fourierCoeffOn_ofReal (hcont.intervalIntegrable_of_Icc hab.le)]
    simp
    ring
  -- termwise comparison
  have hterm : ∀ n : ℤ, ‖fourierCoeffOn hab (fun x => (w x : ℂ)) n‖ ^ 2 -
      (if n = 0 then ‖fourierCoeffOn hab (fun x => (w x : ℂ)) 0‖ ^ 2 else 0) ≤
      ‖fourierCoeffOn hab (fun x => ((deriv w x : ℝ) : ℂ)) n‖ ^ 2 := by
    intro n
    rw [norm_sq_fourierCoeffOn_deriv hper hac n]
    by_cases hn : n = 0
    · subst hn; simp
    · simp only [hn, ↓reduceIte, sub_zero]
      have h1 : (1 : ℝ) ≤ (n : ℝ) ^ 2 := by
        have : (1 : ℤ) ≤ n ^ 2 := by
          have := Int.one_le_abs hn
          nlinarith [sq_abs n]
        exact_mod_cast this
      nlinarith [sq_nonneg ‖fourierCoeffOn hab (fun x => (w x : ℂ)) n‖]
  have hsumw : HasSum (fun n : ℤ => ‖fourierCoeffOn hab (fun x => (w x : ℂ)) n‖ ^ 2 -
      (if n = 0 then ‖fourierCoeffOn hab (fun x => (w x : ℂ)) 0‖ ^ 2 else 0))
      ((2 * Real.pi)⁻¹ • (∫ x in (0 : ℝ)..(2 * Real.pi), w x ^ 2) -
        ‖fourierCoeffOn hab (fun x => (w x : ℂ)) 0‖ ^ 2) := by
    refine hPw.sub ?_
    convert hasSum_ite_eq (0 : ℤ) (‖fourierCoeffOn hab (fun x => (w x : ℂ)) 0‖ ^ 2) using 1
  have hle := hasSum_le hterm hsumw hPd
  -- expand the left side
  set I1 := ∫ t in (0 : ℝ)..(2 * Real.pi), w t with hI1
  set I2 := ∫ t in (0 : ℝ)..(2 * Real.pi), w t ^ 2 with hI2
  have hw1 : IntervalIntegrable w volume 0 (2 * Real.pi) :=
    hcont.intervalIntegrable_of_Icc hab.le
  have hw2 : IntervalIntegrable (fun t => w t ^ 2) volume 0 (2 * Real.pi) :=
    (hcont.pow 2).intervalIntegrable_of_Icc hab.le
  have hexp : ∫ θ in (0 : ℝ)..(2 * Real.pi),
      (w θ - (1 / (2 * Real.pi)) * I1) ^ 2 =
      I2 - (1 / (2 * Real.pi)) * I1 * (2 * I1) + (1 / (2 * Real.pi) * I1) ^ 2 * (2 * Real.pi) := by
    have : ∀ θ : ℝ, (w θ - (1 / (2 * Real.pi)) * I1) ^ 2 =
        w θ ^ 2 - (2 * ((1 / (2 * Real.pi)) * I1)) * w θ + (1 / (2 * Real.pi) * I1) ^ 2 := by
      intro θ; ring
    simp_rw [this]
    rw [intervalIntegral.integral_add (hw2.sub (hw1.const_mul _)) intervalIntegrable_const,
      intervalIntegral.integral_sub hw2 (hw1.const_mul _), intervalIntegral.integral_const_mul]
    simp only [intervalIntegral.integral_const, smul_eq_mul, sub_zero]
    ring
  rw [hexp]
  have hd2 : (2 * Real.pi)⁻¹ • (∫ x in (0 : ℝ)..(2 * Real.pi), deriv w x ^ 2) =
      ∑' n : ℤ, ‖fourierCoeffOn hab (fun x => ((deriv w x : ℝ) : ℂ)) n‖ ^ 2 := hPd.tsum_eq.symm
  rw [hc0] at hle
  rw [smul_eq_mul] at hle
  have key : (2 * Real.pi)⁻¹ * I2 - (1 / (2 * Real.pi) * I1) ^ 2 ≤
      (2 * Real.pi)⁻¹ * ∫ x in (0 : ℝ)..(2 * Real.pi), deriv w x ^ 2 := by
    simpa [smul_eq_mul, hPd.tsum_eq] using hle
  have h2pi : (2 * Real.pi) ≠ 0 := by positivity
  have := mul_le_mul_of_nonneg_left key (by positivity : (0 : ℝ) ≤ 2 * Real.pi)
  have e1 : 2 * Real.pi * ((2 * Real.pi)⁻¹ * I2 - (1 / (2 * Real.pi) * I1) ^ 2) =
      I2 - (1 / (2 * Real.pi)) * I1 * (2 * I1) + (1 / (2 * Real.pi) * I1) ^ 2 * (2 * Real.pi) := by
    field_simp
    ring
  have e2 : 2 * Real.pi * ((2 * Real.pi)⁻¹ * ∫ x in (0 : ℝ)..(2 * Real.pi), deriv w x ^ 2) =
      ∫ x in (0 : ℝ)..(2 * Real.pi), deriv w x ^ 2 := by
    field_simp
  rw [e1, e2] at this
  exact this

end SpontaneousStochasticity.Cellpair
