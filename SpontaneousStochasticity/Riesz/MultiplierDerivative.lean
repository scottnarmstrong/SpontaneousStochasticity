module

public import SpontaneousStochasticity.TranslationSpectral.SpectralCalculus
public import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! # Differentiating a vector in cyclic spectral coordinates

A symbol whose product with the directional frequency is square-integrable
gives a vector with a strong directional derivative.
-/

public section

namespace SpontaneousStochasticity.Riesz

open MeasureTheory BoundedContinuousFunction TranslationSpectral Filter
open scoped ENNReal Topology RealInnerProductSpace

variable {E H : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private theorem characterSlope_bound (a t : ℝ) :
    ‖t⁻¹ • (Complex.exp ((t : ℂ) * (a : ℂ) * Complex.I) - 1)‖ ≤ ‖a‖ := by
  by_cases ht : t = 0
  · simp [ht]
  rw [norm_smul, norm_inv, ← Complex.ofReal_mul, mul_comm _ Complex.I]
  calc
    _ ≤ ‖t‖⁻¹ * ‖t * a‖ :=
      mul_le_mul_of_nonneg_left Real.norm_exp_I_mul_ofReal_sub_one_le (by positivity)
    _ = _ := by rw [norm_mul, ← mul_assoc, inv_mul_cancel₀ (norm_ne_zero_iff.mpr ht), one_mul]

private theorem characterSlope_tendsto (a : ℝ) :
    Tendsto (fun t : ℝ => t⁻¹ • (Complex.exp ((t : ℂ) * (a : ℂ) * Complex.I) - 1))
      (𝓝[≠] 0) (𝓝 ((a : ℂ) * Complex.I)) := by
  have hd : HasDerivAt (fun t : ℝ => (t : ℂ) * ((a : ℂ) * Complex.I))
      ((a : ℂ) * Complex.I) 0 := by
    simpa only [Complex.ofRealCLM_apply, Complex.ofReal_one, one_mul] using
      (Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).mul_const ((a : ℂ) * Complex.I)
  convert hd.cexp.tendsto_slope_zero using 2
  · simp only [zero_add, Complex.ofReal_zero, zero_mul, Complex.exp_zero, mul_assoc]
  · simp

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [BorelSpace E] [FiniteDimensional ℝ E] in
private theorem norm_sq_cyclic_error {μ : Measure E} (g : Lp ℂ 2 μ) :
    ‖g‖ ^ 2 = ∫ ξ, ‖g ξ‖ ^ 2 ∂μ := by
  apply Complex.ofReal_injective
  have hg : (↑(‖g‖ ^ 2) : ℂ) = inner ℂ g g := by
    exact (Complex.ofReal_pow ‖g‖ 2).trans (inner_self_eq_norm_sq_to_K (𝕜 := ℂ) g).symm
  rw [hg, L2.inner_def, ← integral_complex_ofReal]
  exact integral_congr_ae (ae_of_all _ fun ξ => by
    exact (inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (g ξ)).trans (Complex.ofReal_pow ‖g ξ‖ 2).symm)

variable (U : E → H ≃ₗᵢ[ℂ] H)
  (hzero : ∀ v, U 0 v = v) (hadd : ∀ x y v, U (x + y) v = U x (U y v))
  (hcont : ∀ f, Continuous fun x => U x f)

/-- The spectral domain of the directional frequency is a domain for the
strong directional derivative of the translated vector. -/
theorem hasDerivAt_unitarySpectralApply (f : H) (e : E) (m : E → ℂ)
    (hm : MemLp m 2 (unitaryCoefficientMeasure U hzero hadd f (hcont f) : Measure E))
    (hD : MemLp (fun ξ => ((⟪ξ, e⟫ : ℝ) : ℂ) * Complex.I * m ξ) 2
      (unitaryCoefficientMeasure U hzero hadd f (hcont f) : Measure E)) :
    HasDerivAt (fun t : ℝ => U (t • e) (unitarySpectralApply U hzero hadd hcont f m hm))
      (unitarySpectralApply U hzero hadd hcont f _ hD) 0 := by
  let μ : Measure E := unitaryCoefficientMeasure U hzero hadd f (hcont f)
  let J := unitaryCyclicIsometry U hzero hadd f (hcont f)
  let M (t : ℝ) := shellLpMultiply μ (BoundedContinuousFunction.toLp ∞ μ ℂ (innerProbChar (t • e)))
    (hm.toLp m)
  let D := hD.toLp _
  let Q (t : ℝ) := t⁻¹ • (M t - hm.toLp m) - D
  let q (t : ℝ) (ξ : E) := t⁻¹ •
    (Complex.exp ((t : ℂ) * ((⟪ξ, e⟫ : ℝ) : ℂ) * Complex.I) - 1) * m ξ -
    (((⟪ξ, e⟫ : ℝ) : ℂ) * Complex.I * m ξ)
  have hQ (t : ℝ) : (Q t : E → ℂ) =ᵐ[μ] q t := by
    filter_upwards [Lp.coeFn_sub (t⁻¹ • (M t - hm.toLp m)) D,
      Lp.coeFn_smul t⁻¹ (M t - hm.toLp m), Lp.coeFn_sub (M t) (hm.toLp m),
      ae_shellLpMultiply μ (BoundedContinuousFunction.toLp ∞ μ ℂ (innerProbChar (t • e))) (hm.toLp m),
      BoundedContinuousFunction.coeFn_toLp ∞ μ ℂ (innerProbChar (t • e)), hm.coeFn_toLp,
      hD.coeFn_toLp] with ξ h₁ h₂ h₃ h₄ h₅ h₆ h₇
    rw [h₁, Pi.sub_apply, h₂, Pi.smul_apply, h₃, Pi.sub_apply, h₄, h₅, h₆, h₇]
    simp only [q, innerProbChar_apply, real_inner_smul_right, Complex.ofReal_mul,
      sub_mul, one_mul, smul_sub, smul_mul_assoc]
  have hnorm (t : ℝ) :
      ‖Q t‖ ^ 2 = ∫ ξ, ‖q t ξ‖ ^ 2 ∂μ :=
    (norm_sq_cyclic_error (Q t)).trans (integral_congr_ae ((hQ t).mono
      fun _ h => congrArg (fun z : ℂ => ‖z‖ ^ 2) h))
  have hdom (t : ℝ) (ξ : E) :
      ‖q t ξ‖ ^ 2 ≤ 4 * ‖(((⟪ξ, e⟫ : ℝ) : ℂ) * Complex.I * m ξ)‖ ^ 2 := by
    let a : ℂ := t⁻¹ • (Complex.exp ((t : ℂ) * ((⟪ξ, e⟫ : ℝ) : ℂ) * Complex.I) - 1)
    let b : ℂ := ((⟪ξ, e⟫ : ℝ) : ℂ) * Complex.I * m ξ
    have hb : ‖b‖ = ‖⟪ξ, e⟫‖ * ‖m ξ‖ := by
      dsimp only [b]
      rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_I, mul_one]
    have h : ‖q t ξ‖ ≤ ‖⟪ξ, e⟫‖ * ‖m ξ‖ + ‖b‖ :=
      (norm_sub_le (a * m ξ) b).trans (add_le_add_left
        ((norm_mul a (m ξ)).le.trans
          (mul_le_mul_of_nonneg_right (characterSlope_bound ⟪ξ, e⟫ t) (norm_nonneg (m ξ)))) ‖b‖)
    change ‖q t ξ‖ ^ 2 ≤ 4 * ‖b‖ ^ 2
    rw [hb] at h ⊢
    calc
      _ ≤ (‖⟪ξ, e⟫‖ * ‖m ξ‖ + ‖⟪ξ, e⟫‖ * ‖m ξ‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) h _
      _ = _ := by ring
  have hlim : Tendsto (fun t => ‖Q t‖ ^ 2) (𝓝[≠] 0) (𝓝 0) := by
    simp_rw [hnorm]
    have hzeroIntegral : (∫ _ : E, (0 : ℝ) ∂μ) = 0 := integral_zero E ℝ
    nth_rw 3 [← hzeroIntegral]
    apply tendsto_integral_filter_of_dominated_convergence
      (fun ξ => 4 * ‖(((⟪ξ, e⟫ : ℝ) : ℂ) * Complex.I * m ξ)‖ ^ 2)
    · exact .of_forall fun t => ((Lp.aestronglyMeasurable (Q t)).congr (hQ t)).norm.pow _
    · exact .of_forall fun t => ae_of_all _ fun ξ =>
        (Real.norm_of_nonneg (sq_nonneg ‖q t ξ‖)).trans_le (hdom t ξ)
    · exact ((memLp_two_iff_integrable_sq_norm hD.aestronglyMeasurable).mp hD).const_mul 4
    · refine ae_of_all _ fun ξ => ?_
      have ht := ((characterSlope_tendsto ⟪ξ, e⟫).mul_const (m ξ)).sub_const
        (((⟪ξ, e⟫ : ℝ) : ℂ) * Complex.I * m ξ)
      simpa only [q, sub_self, norm_zero, zero_pow two_ne_zero] using ht.norm.pow 2
  have hQlim : Tendsto Q (𝓝[≠] 0) (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    simpa only [Function.comp_def, Real.sqrt_zero, Real.sqrt_sq_eq_abs, abs_of_nonneg (norm_nonneg _)] using
      (Real.continuous_sqrt.tendsto 0).comp hlim
  rw [hasDerivAt_iff_tendsto_slope_zero]
  have hT : Tendsto (fun t => Q t + D) (𝓝[≠] 0) (𝓝 D) := by
    simpa only [zero_add] using hQlim.add_const D
  have hJ : Continuous (J : Lp ℂ 2 μ → H) := J.continuous
  refine ((hJ.tendsto D).comp hT).congr fun t => ?_
  change J (Q t + D) = _
  rw [show Q t + D = t⁻¹ • (M t - hm.toLp m) from sub_add_cancel _ _,
    map_real_smul, map_sub]
  simp only [unitarySpectralApply, zero_smul, hzero, zero_add]
  rw [unitaryCyclicIsometry_intertwines U hzero hadd f (hcont f)]
  exact hJ

end SpontaneousStochasticity.Riesz
