module

public import SpontaneousStochasticity.Deductions.Commutator.Parts
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-! # Cancellation and the coefficient regularization estimates -/

public section

namespace SpontaneousStochasticity.Deductions.Commutator

open MeasureTheory FourierTransform Endpoint
open scoped ENNReal

noncomputable section

variable {d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)
local notation "L²" => Lp (α := E) ℂ 2 volume

open scoped SchwartzMap Convolution ContDiff
open MeasureTheory.Measure Function LineDeriv TemperedDistribution

local notation "mulℝ" => ContinuousLinearMap.lsmul ℝ ℝ
local notation "ι₂" => Lp.toTemperedDistributionCLM ℂ (volume : Measure E) 2

local notation "mulR" => ContinuousLinearMap.mul ℝ ℝ

theorem mass {a : E → ℝ} (hi : (∫ x, a x) = 1) (n : ℕ) :
    (∫ x, kernel a n x) = 1 := by
  unfold kernel
  rw [integral_const_mul, Measure.integral_comp_smul_of_nonneg volume a ((2 : ℝ) ^ n) (hR := by positivity),
    finrank_euclideanSpace_fin, hi, smul_eq_mul, mul_one, pow_mul,
    mul_inv_cancel₀ (by positivity)]

theorem mass_norm {a : E → ℝ} (hn : ∀ x, 0 ≤ a x) (hi : (∫ x, a x) = 1) (n : ℕ) :
    (∫ x, ‖kernel a n x‖) = 1 := by
  have hp (x : E) : 0 ≤ kernel a n x := mul_nonneg (by positivity) (hn _)
  simp_rw [Real.norm_of_nonneg (hp _)]
  exact mass hi n

theorem deriv_mass {a : E → ℝ} (ha : ContDiff ℝ ∞ a) (n : ℕ) (m : E) :
    (∫ x, ‖derivKernel (kernel a n) m x‖) = 2 ^ n * ∫ x, ‖derivKernel a m x‖ := by
  let t := (2 : ℝ) ^ n
  let L : E →L[ℝ] E := t • ContinuousLinearMap.id ℝ E
  have he (x : E) : derivKernel (kernel a n) m x =
      t ^ d * (t * derivKernel a m (t • x)) := by
    have h := (((ha.differentiable (by simp)) (L x)).hasFDerivAt.comp x L.hasFDerivAt).const_mul
      (t ^ d)
    have hk : kernel a n = fun y => t ^ d * (a ∘ L) y := by
      ext y
      simp [kernel, t, L, pow_mul]
    rw [derivKernel, hk, h.fderiv]
    simp [derivKernel, L]
  have ht : 0 < t := by unfold t; positivity
  simp_rw [he, norm_mul, Real.norm_of_nonneg ht.le, Real.norm_of_nonneg (pow_nonneg ht.le d),
    integral_const_mul]
  rw [Measure.integral_comp_smul_of_nonneg volume (fun x => ‖derivKernel a m x‖) t (hR := ht.le),
    finrank_euclideanSpace_fin, smul_eq_mul]
  change _ = t * _
  field_simp

theorem real_deriv {a : E → ℝ} (ha : ContDiff ℝ ∞ a) (hc : HasCompactSupport a)
    {b : E → ℝ} (hb : Continuous b) (x m : E) :
    derivKernel (a ⋆[mulR, volume] b) m x = ∫ y, derivKernel a m (x-y) * b y := by
  let L := (mulR).flip
  have hk : ContDiff ℝ 1 a := ha.of_le (by simp)
  have hd := hc.hasFDerivAt_convolution_right L (hb.locallyIntegrable (μ := volume)) hk x
  rw [derivKernel, ← convolution_flip, hd.fderiv, convolution_def]
  have hi := (hc.fderiv ℝ).convolutionExists_right
    (L.precompR E) (hb.locallyIntegrable (μ := volume)) (hk.continuous_fderiv one_ne_zero) x
  rw [ContinuousLinearMap.integral_apply hi]
  rfl

theorem cancel {a : E → ℝ} (ha : ContDiff ℝ ∞ a) (hc : HasCompactSupport a) (m : E) :
    (∫ z, derivKernel a m z) = 0 := by
  have he : a ⋆[mulR, volume] (fun _ => (1 : ℝ)) = fun _ => ∫ y, a y := by
    ext x
    simp [convolution_def]
  have h := real_deriv ha hc (b := fun _ => 1) continuous_const 0 m
  rw [he, derivKernel, fderiv_const_apply, zero_apply] at h
  simp only [mul_one, integral_sub_left_eq_self] at h
  exact h.symm

theorem oscillation {a b : E → ℝ} (ha : Continuous a) (hc : HasCompactSupport a)
    (hb : Continuous b) (x : E) {Ω : ℝ} (h : ∀ y, a (x-y) ≠ 0 → ‖b y - b x‖ ≤ Ω) :
    ‖(∫ y, a (x-y) * b y) - (∫ y, a y) * b x‖ ≤ (∫ y, ‖a y‖) * Ω := by
  let k := fun y => a (x-y)
  have hk : Continuous k := ha.comp (continuous_const.sub continuous_id)
  have hs : HasCompactSupport k := hc.comp_homeomorph (Homeomorph.subLeft x)
  have hi : Integrable k volume := hk.integrable_of_hasCompactSupport hs
  have hj : Integrable (fun y => k y * b y) volume :=
    (hk.mul hb).integrable_of_hasCompactSupport hs.mul_right
  have ht : (∫ y, k y) = ∫ y, a y := integral_sub_left_eq_self a volume x
  have hu : (∫ y, ‖k y‖) = ∫ y, ‖a y‖ := integral_sub_left_eq_self (fun y => ‖a y‖) volume x
  change ‖(∫ y, k y * b y) - _‖ ≤ _
  rw [← ht, ← hu, ← integral_mul_const, ← integral_sub hj (hi.mul_const _), ← integral_mul_const]
  refine (norm_integral_le_integral_norm _).trans
    (integral_mono (hj.sub (hi.mul_const _)).norm (hi.norm.mul_const _) ?_)
  intro y
  dsimp only
  rw [← mul_sub, norm_mul]
  by_cases hz : k y = 0
  · simp [hz]
  exact mul_le_mul_of_nonneg_left (h y hz) (norm_nonneg _)

/-- The approximation error and the gradient cost use the same local modulus. -/
theorem regularize {a b : E → ℝ} (ha : ContDiff ℝ ∞ a)
    (hs : tsupport a ⊆ Metric.closedBall 0 1) (hn : ∀ x, 0 ≤ a x) (hi : (∫ x, a x) = 1)
    (hb : Continuous b) (l : ℕ) {Ω : ℝ} (h : ∀ x y, ‖y-x‖ ≤ (2 : ℝ)⁻¹ ^ l → ‖b y - b x‖ ≤ Ω) :
    ∃ c : E → ℝ, ContDiff ℝ ∞ c ∧ (∀ x, ‖c x - b x‖ ≤ Ω) ∧
      ∀ m x, ‖derivKernel c m x‖ ≤ (2 ^ l * ∫ z, ‖derivKernel a m z‖) * Ω := by
  have hk := kernel_smooth ha l
  have hc := kernel_compact hs l
  let c := kernel a l ⋆[mulR, volume] b
  refine ⟨c, hc.contDiff_convolution_left mulR hk hb.locallyIntegrable, fun x => ?_, fun m x => ?_⟩
  · have hh := oscillation hk.continuous hc hb x (Ω := Ω) (fun y hy =>
      h x y (by rw [norm_sub_rev]; simpa using kernel_support hs l (subset_tsupport _ hy)))
    rw [mass hi, mass_norm hn hi, one_mul, one_mul] at hh
    unfold c
    rw [← convolution_flip, convolution_def]
    exact hh
  · have hh := oscillation (deriv_smooth hk m).continuous (hc.fderiv_apply ℝ m) hb x
      (Ω := Ω) (fun y hy => h x y (by
        rw [norm_sub_rev]
        simpa using kernel_support hs l ((tsupport_fderiv_apply_subset ℝ m)
          (subset_tsupport (derivKernel (kernel a l) m) hy))))
    rw [cancel hk hc, zero_mul, sub_zero, deriv_mass ha] at hh
    unfold c
    rw [real_deriv hk hc hb]
    exact hh

end

end SpontaneousStochasticity.Deductions.Commutator
