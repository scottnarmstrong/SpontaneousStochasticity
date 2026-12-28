module

public import SpontaneousStochasticity.Interfaces.Domain
import SpontaneousStochasticity.Fractional.BesselNorm
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Analysis.Real.Pi.Bounds

/-! # The whole-space Sobolev estimate from the distributional gradient -/

public section

namespace SpontaneousStochasticity.FourierHarm

open MeasureTheory TemperedDistribution FourierTransform
open scoped ENNReal SchwartzMap LineDeriv Real InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

local notation "L²" => Lp ℂ 2 (volume : Measure E)

private theorem fourier_weighted_derivative_ae (r : ℝ) (u v : L²) (m : E)
    (h : besselPotential E ℂ r (∂_{m} (u : 𝓢'(E, ℂ))) = v) :
    ∀ᵐ x ∂(volume : Measure E), (𝓕 v) x =
      (Complex.ofReal ((1 + ‖x‖ ^ 2) ^ (r / 2)) *
        ((2 * (Real.pi : ℂ) * Complex.I) * Complex.ofReal (inner ℝ x m))) * (𝓕 u) x := by
  let c : ℂ := 2 * (Real.pi : ℂ) * Complex.I
  let a : E → ℂ := fun x => Complex.ofReal (inner ℝ x m)
  let b : E → ℂ := fun x => Complex.ofReal ((1 + ‖x‖ ^ 2) ^ (r / 2))
  have ha : a.HasTemperateGrowth := by dsimp only [a]; fun_prop
  have hb : b.HasTemperateGrowth := by dsimp only [b]; fun_prop
  have hca : (c • a).HasTemperateGrowth := (Function.HasTemperateGrowth.const c).smul ha
  have hg : (b * (c • a)).HasTemperateGrowth := hb.mul hca
  have he : ((𝓕 v : L²) : 𝓢'(E, ℂ)) =
      smulLeftCLM ℂ (b * (c • a)) ((𝓕 u : L²) : 𝓢'(E, ℂ)) := by
    rw [← Lp.fourier_toTemperedDistribution_eq, ← Lp.fourier_toTemperedDistribution_eq, ← h,
      fourier_besselPotential_eq_smulLeftCLM_fourier_apply, fourier_lineDerivOp_eq]
    change smulLeftCLM ℂ b (c • smulLeftCLM ℂ a (𝓕 (u : 𝓢'(E, ℂ)))) = _
    have hc := DFunLike.congr_fun (smulLeftCLM_smul (F := ℂ) ha c)
      (𝓕 (u : 𝓢'(E, ℂ)))
    change smulLeftCLM ℂ (c • a) _ = c • smulLeftCLM ℂ a _ at hc
    rw [← hc, smulLeftCLM_smulLeftCLM_apply hca hb, mul_comm (c • a) b]
  change ∀ᵐ x ∂(volume : Measure E), (𝓕 v) x = (b * (c • a)) x * (𝓕 u) x
  apply ae_eq_of_integral_contDiff_smul_eq
    ((Lp.memLp (𝓕 v)).locallyIntegrable (by norm_num))
    (LocallyIntegrable.continuous_mul hg.1.continuous
      ((Lp.memLp (𝓕 u)).locallyIntegrable (by norm_num)))
  intro test ht htest
  let ψ := htest.comp_left (show Complex.ofRealCLM 0 = 0 from map_zero _)
  have hψ : ContDiff ℝ (⊤ : ℕ∞) (Complex.ofRealCLM ∘ test) :=
    Complex.ofRealCLM.contDiff.comp ht
  let φ := ψ.toSchwartzMap hψ
  have H := congrArg (fun T : 𝓢'(E, ℂ) => T φ) he
  simp only [Lp.toTemperedDistribution_apply, smulLeftCLM_apply_apply,
    SchwartzMap.smulLeftCLM_apply_apply hg, smul_eq_mul] at H
  simpa only [show (φ : E → ℂ) = Complex.ofRealCLM ∘ test from rfl, Function.comp_apply,
    Complex.ofRealCLM_apply, Complex.real_smul, ← mul_assoc, mul_left_comm, mul_comm] using H

private theorem fourier_weight_le (s t : ℝ) (ht : 0 ≤ t) :
    (1 + t ^ 2) ^ s ≤ (2 : ℝ) ^ max (s - 1) 0 +
      (2 * Real.pi) ^ 2 * ((1 + t ^ 2) ^ (s - 1) * t ^ 2) := by
  let a := 1 + t ^ 2
  have ha : 1 ≤ a := le_add_of_nonneg_right (sq_nonneg _)
  have ha₀ : 0 < a := zero_lt_one.trans_le ha
  have hpi : 2 ≤ (2 * Real.pi) ^ 2 := by nlinarith only [Real.pi_gt_three, sq_nonneg (Real.pi - 3)]
  have he : a ^ s = a ^ (s - 1) * a := by
    conv_lhs => rw [show s = (s - 1) + 1 by ring, Real.rpow_add ha₀, Real.rpow_one]
  change a ^ s ≤ _
  rw [he]
  change a ^ (s - 1) * (1 + t ^ 2) ≤ _
  by_cases h : t ≤ 1
  · have ht₂ : t ^ 2 ≤ 1 := by simpa only [one_pow] using pow_le_pow_left₀ ht h 2
    have hlow : a ^ (s - 1) ≤ (2 : ℝ) ^ max (s - 1) 0 :=
      (Real.rpow_le_rpow_of_exponent_le ha (le_max_left _ _)).trans
        (Real.rpow_le_rpow ha₀.le (by dsimp only [a]; linarith only [ht₂]) (le_max_right _ _))
    rw [mul_add, mul_one]
    exact add_le_add hlow (le_mul_of_one_le_left (by positivity) (by linarith only [hpi]))
  · have ht₁ : 1 ≤ t ^ 2 := by
      simpa only [one_pow] using pow_le_pow_left₀ zero_le_one (le_of_not_ge h) 2
    calc
      _ ≤ (2 * Real.pi) ^ 2 * (a ^ (s - 1) * t ^ 2) := by
        rw [mul_left_comm]
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact (by linarith only [ht₁] : 1 + t ^ 2 ≤ 2 * t ^ 2).trans
          (mul_le_mul_of_nonneg_right hpi (sq_nonneg _))
      _ ≤ _ := le_add_of_nonneg_left (by positivity)

/-- A distributional gradient of order s - 1 controls the Bessel norm of an
L² function at order s, with unit coefficient on both terms for s ≤ 1. -/
theorem fourier_bessel_norm_le_of_gradient {ι : Type*} [Fintype ι]
    (e : OrthonormalBasis ι ℝ E) (s : ℝ) (u : L²) (v : ι → L²)
    (hv : ∀ i, besselPotential E ℂ (s - 1) (∂_{e i} (u : 𝓢'(E, ℂ))) = v i) :
    ∃ w : L², besselPotential E ℂ s (u : 𝓢'(E, ℂ)) = w ∧
      ‖w‖ ≤ Real.sqrt ((2 : ℝ) ^ max (s - 1) 0) * ‖u‖ +
        Real.sqrt (∑ i, ‖v i‖ ^ 2) := by
  classical
  let K : ℝ := (2 : ℝ) ^ max (s - 1) 0
  let a (x : E) : ℝ := 1 + ‖x‖ ^ 2
  let p (x : E) : ℝ≥0∞ := ‖(𝓕 u) x‖ₑ ^ (2 : ℕ)
  let q (i : ι) (x : E) : ℝ≥0∞ := ‖(𝓕 (v i)) x‖ₑ ^ (2 : ℕ)
  have hK : 0 ≤ K := by dsimp only [K]; positivity
  have hder := ae_all_iff.2 (fun i => fourier_weighted_derivative_ae (s - 1) u (v i) (e i) (hv i))
  have hpoint : ∀ᵐ x ∂(volume : Measure E),
      ENNReal.ofReal (a x ^ s) * p x ≤ ENNReal.ofReal K * p x + ∑ i, q i x := by
    filter_upwards [hder] with x hx
    have hcoord (i : ι) :
        q i x = ENNReal.ofReal (((2 * Real.pi) ^ 2 * a x ^ (s - 1)) *
          ‖inner ℝ x (e i)‖ ^ 2) * p x := by
      dsimp only [q, p]
      rw [hx i, ← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _),
        ← ENNReal.ofReal_pow (norm_nonneg _), ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      simp only [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_two]
      rw [Real.norm_of_nonneg Real.pi_pos.le, Real.norm_of_nonneg (by positivity :
        0 ≤ a x ^ ((s - 1) / 2))]
      have hpow : (a x ^ ((s - 1) / 2)) ^ 2 = a x ^ (s - 1) := by
        rw [← Real.rpow_mul_natCast (by dsimp only [a]; positivity)]
        congr 1
        push_cast
        ring
      rw [mul_pow, mul_pow, mul_pow, hpow]
      ring
    calc
      _ ≤ ENNReal.ofReal (K + ((2 * Real.pi) ^ 2 * a x ^ (s - 1)) * ‖x‖ ^ 2) * p x := by
        apply mul_le_mul_left (ENNReal.ofReal_le_ofReal _)
        simpa only [K, a, mul_assoc] using fourier_weight_le s ‖x‖ (norm_nonneg x)
      _ = _ := by
        rw [← e.sum_sq_norm_inner_left x, Finset.mul_sum,
          ENNReal.ofReal_add hK (Finset.sum_nonneg fun _ _ => by positivity), add_mul,
          ENNReal.ofReal_sum_of_nonneg (fun _ _ => by positivity), Finset.sum_mul]
        simp only [hcoord]
  have hp : AEMeasurable p (volume : Measure E) :=
    ((Lp.aestronglyMeasurable (𝓕 u)).aemeasurable.enorm).pow_const _
  have hq (i : ι) : AEMeasurable (q i) (volume : Measure E) :=
    ((Lp.aestronglyMeasurable (𝓕 (v i))).aemeasurable.enorm).pow_const _
  have hnorm (f : L²) : (∫⁻ x, ‖(𝓕 f) x‖ₑ ^ (2 : ℕ)) = ENNReal.ofReal ‖f‖ ^ (2 : ℕ) := by
    rw [Fractional.lintegral_enorm_sq_eq_eLpNorm_sq _ _ (Lp.aestronglyMeasurable (𝓕 f)),
      ← Lp.enorm_def, ← ofReal_norm, Lp.norm_fourier_eq]
  apply (Fractional.exists_besselPotential_eq_lp_norm_le_iff s u (by positivity)).2
  change (∫⁻ x, ENNReal.ofReal (a x ^ s) * p x) ≤
    ENNReal.ofReal (Real.sqrt K * ‖u‖ + Real.sqrt (∑ i, ‖v i‖ ^ 2)) ^ (2 : ℕ)
  calc
    _ ≤ ∫⁻ x, ENNReal.ofReal K * p x + ∑ i, q i x := lintegral_mono_ae hpoint
    _ = ENNReal.ofReal K * ENNReal.ofReal ‖u‖ ^ (2 : ℕ) +
        ∑ i, ENNReal.ofReal ‖v i‖ ^ (2 : ℕ) := by
      have hkp : AEMeasurable (fun x => ENNReal.ofReal K * p x) (volume : Measure E) :=
        measurable_const.aemeasurable.mul hp
      rw [lintegral_add_left' hkp, lintegral_const_mul'' _ hp,
        lintegral_finsetSum' _ fun i _ => hq i]
      simp only [p, q, hnorm]
    _ ≤ _ := by
      simp_rw [← ENNReal.ofReal_pow (norm_nonneg _)]
      rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => sq_nonneg _),
        ← ENNReal.ofReal_mul hK, ← ENNReal.ofReal_add (by positivity) (by positivity),
        ← ENNReal.ofReal_pow (by positivity)]
      apply ENNReal.ofReal_le_ofReal
      let S : ℝ := ∑ i, ‖v i‖ ^ 2
      have hS : 0 ≤ S := Finset.sum_nonneg fun i _ => sq_nonneg _
      change K * ‖u‖ ^ 2 + S ≤ (Real.sqrt K * ‖u‖ + Real.sqrt S) ^ 2
      rw [add_sq, mul_pow, Real.sq_sqrt hK, Real.sq_sqrt hS]
      linarith only [show 0 ≤ 2 * (Real.sqrt K * ‖u‖) * Real.sqrt S by positivity]

/-- The Fourier estimate in the domain theorem's real-valued norm interface. -/
theorem fourier_hasSobolevNormLE_of_gradient {d : ℕ} (s : ℝ)
    {f : Homogenization.Vec d → ℝ} {B C : ℝ}
    (u : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (hu : ∀ᵐ x ∂volume, u x = Complex.ofReal (f (WithLp.ofLp x))) (hB : ‖u‖ ≤ B)
    (hC : Interfaces.Domain.hasDomainGradientSobolevNormLE (s - 1) f C) :
    HasSobolevNormLE s f (Real.sqrt ((2 : ℝ) ^ max (s - 1) 0) * B + C) := by
  obtain ⟨u', v, hu', hv, hC⟩ := hC
  have he : u' = u := Lp.ext (Filter.EventuallyEq.trans hu' (Filter.EventuallyEq.symm hu))
  subst u'
  let e := EuclideanSpace.basisFun (Fin d) ℝ
  obtain ⟨w, hw, hn⟩ := fourier_bessel_norm_le_of_gradient e s u v (fun i => by
    simpa only [e, EuclideanSpace.basisFun_apply] using hv i)
  exact ⟨u, w, hu, hw, hn.trans (add_le_add
    (mul_le_mul_of_nonneg_left hB (Real.sqrt_nonneg _)) hC)⟩

end SpontaneousStochasticity.FourierHarm
