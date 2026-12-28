module

public import SpontaneousStochasticity.Fractional.BesselNorm
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Analysis.Real.Pi.Bounds

/-! # The reverse Fourier estimate from a negative-order gradient -/

public section

namespace SpontaneousStochasticity.CurrentOperatorLimit

open MeasureTheory TemperedDistribution FourierTransform
open scoped ENNReal SchwartzMap LineDeriv Real InnerProductSpace

private theorem fourier_directional_derivative_ae
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (u g : Lp ℂ 2 (volume : Measure E)) (m : E)
    (h : ∂_{m} (u : 𝓢'(E, ℂ)) = g) :
    ∀ᵐ x ∂(volume : Measure E), (𝓕 g) x =
      ((2 * (Real.pi : ℂ) * Complex.I) * Complex.ofReal (inner ℝ x m)) * (𝓕 u) x := by
  let c : ℂ := 2 * (Real.pi : ℂ) * Complex.I
  let a : E → ℂ := fun x => Complex.ofReal (inner ℝ x m)
  have ha : a.HasTemperateGrowth := by dsimp only [a]; fun_prop
  have hca : (c • a).HasTemperateGrowth := (Function.HasTemperateGrowth.const c).smul ha
  have he : ((𝓕 g : Lp ℂ 2 (volume : Measure E)) : 𝓢'(E, ℂ)) =
      smulLeftCLM ℂ (c • a) ((𝓕 u : Lp ℂ 2 (volume : Measure E)) : 𝓢'(E, ℂ)) := by
    rw [smulLeftCLM_smul ha, ← Lp.fourier_toTemperedDistribution_eq,
      ← Lp.fourier_toTemperedDistribution_eq, ← h, fourier_lineDerivOp_eq]
    rfl
  change ∀ᵐ x ∂(volume : Measure E), (𝓕 g) x = (c • a) x * (𝓕 u) x
  apply ae_eq_of_integral_contDiff_smul_eq
    ((Lp.memLp (𝓕 g)).locallyIntegrable (by norm_num))
    (LocallyIntegrable.continuous_mul hca.1.continuous
      ((Lp.memLp (𝓕 u)).locallyIntegrable (by norm_num)))
  · intro test ht htest
    let ψ := htest.comp_left (show Complex.ofRealCLM 0 = 0 from map_zero _)
    have hψ : ContDiff ℝ (⊤ : ℕ∞) (Complex.ofRealCLM ∘ test) :=
      Complex.ofRealCLM.contDiff.comp ht
    let φ := ψ.toSchwartzMap hψ
    have H := congrArg (fun T : 𝓢'(E, ℂ) => T φ) he
    simp only [Lp.toTemperedDistribution_apply, smulLeftCLM_apply_apply,
      SchwartzMap.smulLeftCLM_apply_apply hca, smul_eq_mul] at H
    simpa only [show (φ : E → ℂ) = Complex.ofRealCLM ∘ test from rfl, Function.comp_apply,
      Complex.ofRealCLM_apply, Complex.real_smul, ← mul_assoc, mul_left_comm, mul_comm] using H

/-- The derivative multiplier and an orthonormal basis bound the positive
Bessel norm by the L² norm plus the square sum of the negative-order
bounds for the derivatives. -/
theorem exists_besselPotential_norm_le_of_gradient {E ι : Type*} [Fintype ι]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    (e : OrthonormalBasis ι ℝ E) {s : ℝ} (hs : s ≤ 1)
    (u : Lp ℂ 2 (volume : Measure E)) (g : ι → Lp ℂ 2 (volume : Measure E))
    (h : ∀ i, ∂_{e i} (u : 𝓢'(E, ℂ)) = g i)
    (v : ι → Lp ℂ 2 (volume : Measure E))
    (hv : ∀ i, besselPotential E ℂ (s - 1) (g i : 𝓢'(E, ℂ)) = v i)
    (C : ι → ℝ) (hC : ∀ i, ‖v i‖ ≤ C i) :
    ∃ w : Lp ℂ 2 (volume : Measure E), besselPotential E ℂ s (u : 𝓢'(E, ℂ)) = w ∧
      ‖w‖ ≤ ‖u‖ + Real.sqrt (∑ i, C i ^ 2) := by
  classical
  let a (x : E) : ℝ := 1 + ‖x‖ ^ 2
  let p (x : E) : ℝ≥0∞ := ‖(𝓕 u) x‖ₑ ^ (2 : ℕ)
  let q (i : ι) (x : E) : ℝ≥0∞ := ENNReal.ofReal (a x ^ (s - 1)) * ‖(𝓕 (g i)) x‖ₑ ^ (2 : ℕ)
  have ha (x : E) : 0 < a x := by dsimp only [a]; positivity
  have hpi : 1 ≤ 2 * Real.pi := by linarith [Real.pi_gt_three]
  have hder := ae_all_iff.2 (fun i => fourier_directional_derivative_ae u (g i) (e i) (h i))
  have hpoint : ∀ᵐ x ∂(volume : Measure E),
      ENNReal.ofReal (a x ^ s) * p x ≤ p x + ∑ i, q i x := by
    filter_upwards [hder] with x hx
    have hweight : a x ^ s = a x ^ (s - 1) * (1 + ‖x‖ ^ 2) := by
      conv_lhs => rw [show s = (s - 1) + 1 by ring, Real.rpow_add (ha x), Real.rpow_one]
    have hlow : a x ^ (s - 1) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (le_add_of_nonneg_right (sq_nonneg _)) (sub_nonpos.mpr hs)
    have hcoord (i : ι) : ENNReal.ofReal (a x ^ (s - 1) * ‖inner ℝ x (e i)‖ ^ 2) * p x ≤ q i x := by
      have hh := congrArg norm (hx i)
      simp only [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_two] at hh
      rw [Real.norm_of_nonneg Real.pi_pos.le] at hh
      have hnorm : ‖inner ℝ x (e i)‖ * ‖(𝓕 u) x‖ ≤ ‖(𝓕 (g i)) x‖ := by
        rw [hh]
        simpa only [mul_assoc, one_mul] using
          mul_le_mul_of_nonneg_right hpi (mul_nonneg (norm_nonneg _) (norm_nonneg _))
      dsimp only [q, p]
      rw [← ofReal_norm, ← ofReal_norm,
        ← ENNReal.ofReal_pow (norm_nonneg _), ← ENNReal.ofReal_pow (norm_nonneg _),
        ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
      apply ENNReal.ofReal_le_ofReal
      rw [mul_assoc, ← mul_pow]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hnorm 2) (by positivity)
    rw [hweight, mul_add, mul_one, ENNReal.ofReal_add (by positivity) (by positivity),
      add_mul, ← e.sum_sq_norm_inner_left x, Finset.mul_sum,
      ENNReal.ofReal_sum_of_nonneg (fun _ _ => by positivity), Finset.sum_mul]
    have hlo := mul_le_mul_left (ENNReal.ofReal_le_ofReal hlow) (p x)
    rw [ENNReal.ofReal_one, one_mul] at hlo
    exact add_le_add hlo
      (Finset.sum_le_sum fun i _ => hcoord i)
  have hp : AEMeasurable p (volume : Measure E) :=
    ((Lp.aestronglyMeasurable (𝓕 u)).aemeasurable.enorm).pow_const _
  have hq (i : ι) : AEMeasurable (q i) (volume : Measure E) := by
    have hbase : Continuous (fun x : E => a x ^ (s - 1)) := by
      apply Continuous.rpow_const (by dsimp only [a]; fun_prop)
      exact fun x => Or.inl (ha x).ne'
    exact hbase.measurable.ennreal_ofReal.aemeasurable.mul
      ((Lp.aestronglyMeasurable (𝓕 (g i))).aemeasurable.enorm.pow_const _)
  have hU : (∫⁻ x, p x) = ENNReal.ofReal ‖u‖ ^ (2 : ℕ) := by
    dsimp only [p]
    rw [Fractional.lintegral_enorm_sq_eq_eLpNorm_sq _ _ (Lp.aestronglyMeasurable (𝓕 u)),
      ← Lp.enorm_def, ← ofReal_norm, Lp.norm_fourier_eq]
  have hV (i : ι) : (∫⁻ x, q i x) ≤ ENNReal.ofReal (C i) ^ (2 : ℕ) :=
    (Fractional.exists_besselPotential_eq_lp_norm_le_iff (s - 1) (g i)
      ((norm_nonneg _).trans (hC i))).1 ⟨v i, hv i, hC i⟩
  apply (Fractional.exists_besselPotential_eq_lp_norm_le_iff s u
    (add_nonneg (norm_nonneg _) (Real.sqrt_nonneg _))).2
  calc
    _ ≤ ∫⁻ x, p x + ∑ i, q i x := lintegral_mono_ae hpoint
    _ = (∫⁻ x, p x) + ∑ i, ∫⁻ x, q i x := by
      rw [lintegral_add_left' hp, lintegral_finsetSum' _ fun i _ => hq i]
    _ ≤ ENNReal.ofReal ‖u‖ ^ (2 : ℕ) + ∑ i, ENNReal.ofReal (C i) ^ (2 : ℕ) := by
      rw [hU]
      exact add_le_add_right (Finset.sum_le_sum fun i _ => hV i) _
    _ ≤ ENNReal.ofReal (‖u‖ + Real.sqrt (∑ i, C i ^ 2)) ^ (2 : ℕ) := by
      have hn (i : ι) : 0 ≤ C i := (norm_nonneg _).trans (hC i)
      simp_rw [← ENNReal.ofReal_pow (hn _)]
      rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => sq_nonneg _),
        ← ENNReal.ofReal_pow (norm_nonneg _), ← ENNReal.ofReal_add (sq_nonneg _) (by positivity),
        ← ENNReal.ofReal_pow (by positivity)]
      apply ENNReal.ofReal_le_ofReal
      let S : ℝ := ∑ i, C i ^ 2
      have hS : 0 ≤ S := Finset.sum_nonneg fun i _ => sq_nonneg (C i)
      change ‖u‖ ^ 2 + S ≤ (‖u‖ + Real.sqrt S) ^ 2
      nlinarith only [Real.sq_sqrt hS,
        mul_nonneg (norm_nonneg u) (Real.sqrt_nonneg S)]

end SpontaneousStochasticity.CurrentOperatorLimit
