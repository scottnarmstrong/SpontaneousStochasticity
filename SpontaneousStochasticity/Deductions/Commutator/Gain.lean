module

public import SpontaneousStochasticity.Deductions.Commutator.Bernstein
import SpontaneousStochasticity.Endpoint.FourierConvolution
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-! # Fourier gain for rescaled smooth kernels -/

public section

namespace SpontaneousStochasticity.Deductions.Commutator

open MeasureTheory FourierTransform Endpoint
open scoped ENNReal

noncomputable section

variable {d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)
local notation "L²" => Lp (α := E) ℂ 2 volume

open scoped SchwartzMap Convolution ContDiff Real
open Function

@[expose] def kernel (a : E → ℝ) (n : ℕ) (x : E) := (2 : ℝ) ^ (n*d) * a ((2 : ℝ) ^ n • x)

theorem kernel_smooth {a : E → ℝ} (ha : ContDiff ℝ ∞ a) (n : ℕ) :
    ContDiff ℝ ∞ (kernel a n) := by unfold kernel; fun_prop

theorem kernel_support {a : E → ℝ} (ha : tsupport a ⊆ Metric.closedBall 0 1) (n : ℕ) :
    tsupport (kernel a n) ⊆ Metric.closedBall 0 ((2 : ℝ)⁻¹ ^ n) := by
  apply closure_minimal _ Metric.isClosed_closedBall
  intro x hx
  have hm : (2 : ℝ) ^ n • x ∈ tsupport a :=
    subset_tsupport a (show a ((2 : ℝ) ^ n • x) ≠ 0 from
      fun h => hx (by simp [kernel, h]))
  have h := ha hm
  rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_of_nonneg (by positivity)] at h
  rw [Metric.mem_closedBall, dist_zero_right, inv_pow, ← one_div, le_div_iff₀ (by positivity), mul_comm]
  exact h

theorem kernel_compact {a : E → ℝ} (ha : tsupport a ⊆ Metric.closedBall 0 1) (n : ℕ) :
    HasCompactSupport (kernel a n) :=
  (isCompact_closedBall _ _).of_isClosed_subset (isClosed_tsupport _) (kernel_support ha n)

theorem kernel_scale (a : E → ℝ) (n : ℕ) (ξ : E) :
    𝓕 (Complex.ofReal ∘ kernel a n) ξ =
      𝓕 (Complex.ofReal ∘ a) (((2 : ℝ)⁻¹ ^ n) • ξ) := by
  let t : ℝ := (2 : ℝ) ^ n
  let p : E → ℂ := fun x => Real.fourierChar (-inner ℝ x (t⁻¹ • ξ)) • Complex.ofReal (a x)
  have ht : 0 < t := by unfold t; positivity
  have he (x : E) : inner ℝ (t • x) (t⁻¹ • ξ) = inner ℝ x ξ := by
    rw [real_inner_smul_left, real_inner_smul_right, ← mul_assoc, mul_inv_cancel₀ ht.ne', one_mul]
  rw [inv_pow, Real.fourier_eq, Real.fourier_eq]
  calc
    _ = ∫ x, (t ^ d) • p (t • x) ∂volume := by
      apply integral_congr_ae
      filter_upwards with x
      have hk : kernel a n x = t ^ d * a (t • x) := by simp only [kernel, t, pow_mul]
      rw [comp_apply, hk]
      change Real.fourierChar (-inner ℝ x ξ) • Complex.ofReal (t ^ d * a (t • x)) = _
      rw [Complex.ofReal_mul, ← Complex.real_smul]
      dsimp only [p]
      rw [he]
      exact smul_comm _ _ _
    _ = _ := by
      rw [integral_smul, Measure.integral_comp_smul_of_nonneg volume p t (hR := ht.le),
        finrank_euclideanSpace_fin, smul_smul, mul_inv_cancel₀ (pow_ne_zero _ ht.ne'), one_smul]
      rfl

/-- A single constant controls every rescaled Fourier multiplier in Lemma 10.8. -/
theorem kernel_decay {a : E → ℝ} (ha : ContDiff ℝ ∞ a)
    (hs : tsupport a ⊆ Metric.closedBall 0 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ n l : ℕ, ∀ ξ ∈ shell l,
      ‖𝓕 (Complex.ofReal ∘ kernel a n) ξ‖ ≤ C * ((2 : ℝ)⁻¹ ^ (l - n)) ^ 2 := by
  have hc : HasCompactSupport a :=
    (isCompact_closedBall _ _).of_isClosed_subset (isClosed_tsupport _) hs
  let φ : 𝓢(E, ℂ) := 𝓕 ((hc.comp_left Complex.ofReal_zero).toSchwartzMap
    (Complex.ofRealCLM.contDiff.comp ha))
  have he (ξ : E) : 𝓕 (Complex.ofReal ∘ a) ξ = φ ξ := by
    unfold φ
    rw [SchwartzMap.fourier_coe]
    rfl
  obtain ⟨L, hL, hl⟩ := φ.decay 0 0
  obtain ⟨D, hD, hd⟩ := φ.decay 2 0
  refine ⟨max L D + 1, by positivity, fun n l ξ hx => ?_⟩
  rw [kernel_scale, he]
  let η := ((2 : ℝ)⁻¹ ^ n) • ξ
  by_cases hn : l ≤ n
  · rw [Nat.sub_eq_zero_of_le hn, pow_zero, one_pow, mul_one]
    exact (show ‖φ η‖ ≤ L by simpa using hl η).trans
      ((le_max_left L D).trans (le_add_of_nonneg_right zero_le_one))
  have hξ := hx.1.resolve_left (show l ≠ 0 by omega)
  have hη : (2 : ℝ) ^ (l-n) ≤ ‖η‖ := by
    unfold η
    rw [norm_smul, Real.norm_of_nonneg (by positivity), inv_pow,
      pow_sub₀ 2 (by norm_num : (2 : ℝ) ≠ 0) (by omega : n ≤ l), mul_comm ((2 : ℝ) ^ l)]
    exact mul_le_mul_of_nonneg_left hξ (by positivity)
  rw [inv_pow (2 : ℝ) (l-n), inv_pow ((2 : ℝ) ^ (l-n)) 2, ← div_eq_mul_inv, le_div_iff₀ (by positivity), mul_comm]
  exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hη 2)
    (norm_nonneg _)).trans ((show ‖η‖ ^ 2 * ‖φ η‖ ≤ D by simpa using hd η).trans
      ((le_max_right L D).trans (le_add_of_nonneg_right zero_le_one)))

end

end SpontaneousStochasticity.Deductions.Commutator
