module

public import SpontaneousStochasticity.Endpoint.KernelScale
public import Mathlib.Analysis.Fourier.LpSpace
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Analysis.Calculus.MeanValue

/-! # Fourier scaling and decay of the dyadic smoothing kernels -/

public section

namespace SpontaneousStochasticity.Endpoint

open Function MeasureTheory FourierTransform LineDeriv
open scoped SchwartzMap ContDiff

variable {d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

private noncomputable def kernelSchwartz (n : ℕ) : 𝓢(E, ℂ) :=
  ((hasCompactSupport_dyadicMollifier n).comp_left Complex.ofReal_zero).toSchwartzMap
    (Complex.ofRealCLM.contDiff.comp (dyadicMollifier_contDiff n))

private theorem kernelSchwartz_apply (n : ℕ) (x : E) :
    kernelSchwartz (d := d) n x = Complex.ofReal (dyadicMollifier n x) := rfl

/-- Fourier symbol of `S_n` in the Plancherel convention. -/
@[expose] noncomputable def dyadicMollifierSymbol (n : ℕ) : E → ℂ :=
  𝓕 (fun x : E => Complex.ofReal (dyadicMollifier n x))

theorem dyadicMollifierSymbol_scale (n : ℕ) (ξ : E) :
    dyadicMollifierSymbol n ξ = dyadicMollifierSymbol 0 (((2 : ℝ)⁻¹ ^ n) • ξ) := by
  let t : ℝ := (2 : ℝ) ^ n
  let p : E → ℂ := fun x => Real.fourierChar (-inner ℝ x (t⁻¹ • ξ)) •
    Complex.ofReal (dyadicMollifier 0 x)
  have ht : 0 < t := by unfold t; positivity
  have he (x : E) : inner ℝ (t • x) (t⁻¹ • ξ) = inner ℝ x ξ := by
    rw [real_inner_smul_left, real_inner_smul_right, ← mul_assoc, mul_inv_cancel₀ ht.ne', one_mul]
  have hk (x : E) : dyadicMollifier n x = t ^ d * dyadicMollifier 0 (t • x) := by
    simp only [dyadicMollifier, t, Nat.zero_mul, pow_zero, one_mul, one_smul, pow_mul]
  change 𝓕 (Complex.ofReal ∘ dyadicMollifier n) ξ = _
  rw [dyadicMollifierSymbol, Real.fourier_eq, Real.fourier_eq, inv_pow]
  calc
    _ = ∫ x, (t ^ d) • p (t • x) ∂volume := by
      apply integral_congr_ae
      filter_upwards with x
      change Real.fourierChar (-inner ℝ x ξ) • Complex.ofReal (dyadicMollifier n x) = _
      rw [hk, Complex.ofReal_mul, ← Complex.real_smul]
      dsimp only [p]
      rw [he]
      exact smul_comm _ _ _
    _ = _ := by
      rw [integral_smul, Measure.integral_comp_smul_of_nonneg volume p t (hR := ht.le),
        finrank_euclideanSpace_fin, smul_smul, mul_inv_cancel₀ (pow_ne_zero _ ht.ne'), one_smul]

theorem dyadicMollifierSymbol_zero_frequency (n : ℕ) :
    dyadicMollifierSymbol (d := d) n 0 = 1 := by
  rw [dyadicMollifierSymbol, Real.fourier_eq]
  simp only [inner_zero_right, neg_zero, AddChar.map_zero_eq_one, one_smul]
  change (∫ x, Complex.ofRealCLM (dyadicMollifier n x) ∂volume) = _
  rw [Complex.ofRealCLM.integral_comp_comm
    ((dyadicMollifier_contDiff n).continuous.integrable_of_hasCompactSupport
      (hasCompactSupport_dyadicMollifier n)), integral_dyadicMollifier]
  rfl

theorem norm_dyadicMollifierSymbol_le_one (n : ℕ) (ξ : E) :
    ‖dyadicMollifierSymbol n ξ‖ ≤ 1 := by
  rw [dyadicMollifierSymbol, Real.fourier_eq]
  calc
    _ ≤ ∫ x : E, ‖(Real.fourierChar (-inner ℝ x ξ)) •
        Complex.ofReal (dyadicMollifier n x)‖ ∂volume := norm_integral_le_integral_norm _
    _ = _ := by
      simp_rw [Circle.norm_smul, Complex.norm_real,
        fun x : E => Real.norm_of_nonneg (dyadicMollifier_nonneg n x)]
      exact integral_dyadicMollifier n

theorem fourier_dyadicMollifierDeriv (n : ℕ) (m ξ : E) :
    𝓕 (fun x : E => Complex.ofReal (dyadicMollifierDeriv n m x)) ξ =
      (2 * Real.pi * Complex.I) * Complex.ofReal (inner ℝ ξ m) * dyadicMollifierSymbol n ξ := by
  have hd : ((lineDerivOp m (kernelSchwartz (d := d) n) : 𝓢(E, ℂ)) : E → ℂ) =
      fun x => Complex.ofReal (dyadicMollifierDeriv n m x) := by
    funext x
    rw [SchwartzMap.lineDerivOp_apply_eq_fderiv]
    have h := Complex.ofRealCLM.hasFDerivAt.comp x
      (((dyadicMollifier_contDiff n).differentiable (by simp) x).hasFDerivAt)
    change fderiv ℝ (Complex.ofRealCLM ∘ dyadicMollifier n) x m = _
    rw [h.fderiv]
    rfl
  have h := congrArg (fun φ : 𝓢(E, ℂ) => φ ξ)
    (SchwartzMap.fourier_lineDerivOp_eq (kernelSchwartz (d := d) n) m)
  change 𝓕 (lineDerivOp m (kernelSchwartz (d := d) n) : 𝓢(E, ℂ)) ξ = _ at h
  rw [SchwartzMap.fourier_coe, hd] at h
  have hg : (fun x : E => inner ℝ x m).HasTemperateGrowth :=
    ((innerSL ℝ).flip m).hasTemperateGrowth
  rw [h, smul_apply, SchwartzMap.smulLeftCLM_apply_apply hg, SchwartzMap.fourier_coe]
  change (2 * Real.pi * Complex.I) * (Complex.ofReal (inner ℝ ξ m) *
    dyadicMollifierSymbol n ξ) = _
  ring

/-- The two Fourier multipliers in the piece estimate are linear at the
origin and decay at least quadratically away from it. -/
theorem exists_dyadicMollifierSymbol_decay :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ξ : E,
      (1 + ‖ξ‖) * ‖dyadicMollifierSymbol 0 ξ - dyadicMollifierSymbol 0 ((2 : ℝ) • ξ)‖ ≤
        C * min ‖ξ‖ ((‖ξ‖ ^ (2 : ℕ))⁻¹) ∧
      ‖ξ‖ * ‖dyadicMollifierSymbol 0 ξ‖ ≤ C * min ‖ξ‖ ((‖ξ‖ ^ (2 : ℕ))⁻¹) := by
  let φ : 𝓢(E, ℂ) := 𝓕 (kernelSchwartz 0)
  have hφ (x : E) : φ x = dyadicMollifierSymbol 0 x := by
    rw [show φ = 𝓕 (kernelSchwartz 0) from rfl, SchwartzMap.fourier_coe]
    rfl
  obtain ⟨L, _, hL⟩ := φ.decay 0 1
  obtain ⟨D, _, hD⟩ := φ.decay 3 0
  have hD' (x : E) : ‖x‖ ^ (3 : ℕ) * ‖φ x‖ ≤ D := by
    simpa only [norm_iteratedFDeriv_zero] using hD x
  have hL' (x : E) : ‖fderiv ℝ (φ : E → ℂ) x‖ ≤ L := by
    simpa only [pow_zero, one_mul, norm_iteratedFDeriv_one] using hL x
  have hLip : LipschitzWith ⟨max L 0, le_max_right _ _⟩ (φ : E → ℂ) :=
    lipschitzWith_of_nnnorm_fderiv_le φ.differentiable
      (fun x => NNReal.coe_le_coe.mp ((hL' x).trans (le_max_left L 0)))
  let C := 4 * (max L 0 + max D 0 + 1)
  have hC : 0 ≤ C := by dsimp [C]; positivity
  refine ⟨C, hC, fun ξ => ?_⟩
  let r := ‖ξ‖
  have hr : 0 ≤ r := norm_nonneg _
  have h2 : ‖(2 : ℝ) • ξ‖ = 2 * r := by rw [norm_smul]; norm_num; rfl
  have hdif : ‖φ ξ - φ ((2 : ℝ) • ξ)‖ ≤ max L 0 * r := by
    have H := hLip.dist_le_mul ξ ((2 : ℝ) • ξ)
    rw [dist_eq_norm, dist_eq_norm, show ξ - (2 : ℝ) • ξ = -ξ by module, norm_neg] at H
    exact H
  have hC₁ : 2 * max L 0 ≤ C := by
    dsimp [C]
    linarith only [le_max_right L 0, le_max_right D 0]
  have hC₂ : 4 * max D 0 ≤ C := by
    dsimp [C]
    linarith only [le_max_right L 0]
  have hC₃ : 1 ≤ C := by
    dsimp [C]
    linarith only [le_max_right L 0, le_max_right D 0]
  by_cases h0 : r = 0
  · have hξ : ξ = 0 := norm_eq_zero.mp h0
    subst ξ
    simp
  by_cases h1 : r ≤ 1
  · have hp : r ≤ (r ^ (2 : ℕ))⁻¹ := by
      rw [← one_div]
      apply (le_div_iff₀ (pow_pos (lt_of_le_of_ne hr (Ne.symm h0)) _)).mpr
      exact (mul_le_mul_of_nonneg_right h1 (sq_nonneg r)).trans
        (by simpa only [one_mul] using pow_le_one₀ hr h1 (n := 2))
    rw [min_eq_left hp, ← hφ, ← hφ]
    constructor
    · calc
        _ ≤ 2 * (max L 0 * r) := mul_le_mul (by linarith) hdif (norm_nonneg _) (by norm_num)
        _ ≤ C * r := by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hC₁ hr
    · exact (mul_le_mul_of_nonneg_left (norm_dyadicMollifierSymbol_le_one 0 ξ) hr).trans
        (by simpa only [mul_one, one_mul] using mul_le_mul_of_nonneg_right hC₃ hr)
  · have hr' : 0 < r := zero_lt_one.trans (lt_of_not_ge h1)
    have h1' : 1 ≤ r := le_of_lt (lt_of_not_ge h1)
    have hp : (r ^ (2 : ℕ))⁻¹ ≤ r := by
      rw [← one_div]
      apply (div_le_iff₀ (pow_pos hr' _)).mpr
      exact one_le_mul_of_one_le_of_one_le h1' (one_le_pow₀ h1')
    have hfar (x : E) (hx : r ≤ ‖x‖) : ‖φ x‖ ≤ max D 0 / r ^ (3 : ℕ) := by
      apply (le_div_iff₀ (pow_pos hr' _)).mpr
      calc
        _ ≤ ‖x‖ ^ (3 : ℕ) * ‖φ x‖ := by
          rw [mul_comm (‖φ x‖)]
          exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hr hx 3) (norm_nonneg _)
        _ ≤ _ := (hD' x).trans (le_max_left _ _)
    have ha := hfar ξ le_rfl
    have hb := hfar ((2 : ℝ) • ξ) (by rw [h2]; linarith)
    rw [min_eq_right hp, ← hφ, ← hφ]
    constructor
    · calc
        _ ≤ (2 * r) * (max D 0 / r ^ (3 : ℕ) + max D 0 / r ^ (3 : ℕ)) :=
          mul_le_mul (by linarith) ((norm_sub_le _ _).trans (add_le_add ha hb))
            (norm_nonneg _) (by positivity)
        _ = (4 * max D 0) * (r ^ (2 : ℕ))⁻¹ := by field_simp; ring
        _ ≤ _ := mul_le_mul_of_nonneg_right hC₂ (by positivity)
    · calc
        _ ≤ r * (max D 0 / r ^ (3 : ℕ)) := mul_le_mul_of_nonneg_left ha hr
        _ = max D 0 * (r ^ (2 : ℕ))⁻¹ := by field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_right (by
          linarith only [hC₂, le_max_right D 0]) (by positivity)

end SpontaneousStochasticity.Endpoint
