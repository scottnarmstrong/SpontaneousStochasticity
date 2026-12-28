module

public import SpontaneousStochasticity.Riesz.MatrixMultiplier
public import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-! # Smooth frequency truncations of the Euclidean gradient symbol

Each entry is cut off smoothly near zero and at large frequencies.
Its inverse Fourier transform is an integrable Schwartz kernel. The
positive character in the stationary calculus has no factor of `2π`,
so the spatial Fourier argument is scaled explicitly.
-/

public section

namespace SpontaneousStochasticity.Riesz

open MeasureTheory EuclideanProjection BoundedContinuousFunction Filter
open scoped FourierTransform SchwartzMap RealInnerProductSpace Topology

variable {d : ℕ}

private noncomputable def frequencyBump : ContDiffBump (0 : EuclideanSpace ℝ (Fin d)) :=
  ⟨1, 2, by norm_num, by norm_num⟩

private def frequencyRadius (n : ℕ) : ℝ := (n : ℝ) + 1

private theorem frequencyRadius_pos (n : ℕ) : 0 < frequencyRadius n := by
  dsimp [frequencyRadius]
  positivity

private noncomputable def frequencyCutoff (n : ℕ) (ξ : EuclideanSpace ℝ (Fin d)) : ℝ :=
  frequencyBump ((frequencyRadius n)⁻¹ • ξ) * (1 - frequencyBump (frequencyRadius n • ξ))

/-- The smoothly truncated matrix entry, in the coordinates of the
stationary spectral measure. -/
noncomputable def regularizedRieszSymbol (n : ℕ) (i j : Fin d)
    (ξ : EuclideanSpace ℝ (Fin d)) : ℂ :=
  (frequencyCutoff n ξ * euclideanGradientSymbol ξ i j : ℝ)

private theorem frequencyCutoff_contDiff (n : ℕ) :
    ContDiff ℝ (⊤ : ℕ∞) (frequencyCutoff (d := d) n) := by
  apply (frequencyBump.contDiff.comp (contDiff_id.const_smul _)).mul
  exact contDiff_const.sub (frequencyBump.contDiff.comp (contDiff_id.const_smul _))

private theorem regularizedRieszSymbol_contDiff (n : ℕ) (i j : Fin d) :
    ContDiff ℝ (⊤ : ℕ∞) (regularizedRieszSymbol n i j) := by
  rw [contDiff_iff_contDiffAt]
  intro ξ
  by_cases hξ : ξ = 0
  · subst ξ
    have hc : Continuous (fun x : EuclideanSpace ℝ (Fin d) => frequencyRadius n • x) := by
      fun_prop
    have hlim : Tendsto (fun x : EuclideanSpace ℝ (Fin d) => frequencyRadius n • x)
        (𝓝 0) (𝓝 0) := by simpa only [smul_zero] using hc.tendsto 0
    have he := (frequencyBump (d := d)).eventuallyEq_one.comp_tendsto hlim
    apply (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq
    filter_upwards [he] with x hx
    dsimp only [Function.comp_apply, Pi.one_apply] at hx
    simp [regularizedRieszSymbol, frequencyCutoff, hx]
  · have hi : ContDiff ℝ (⊤ : ℕ∞) (fun x : EuclideanSpace ℝ (Fin d) => x i) :=
      (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin d => ℝ) i).contDiff
    have hj : ContDiff ℝ (⊤ : ℕ∞) (fun x : EuclideanSpace ℝ (Fin d) => x j) :=
      (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin d => ℝ) j).contDiff
    have hnorm : ContDiff ℝ (⊤ : ℕ∞) (fun x : EuclideanSpace ℝ (Fin d) => ‖x‖ ^ 2) :=
      contDiff_norm_sq ℝ
    exact Complex.ofRealCLM.contDiff.contDiffAt.comp ξ ((frequencyCutoff_contDiff n).contDiffAt.mul
      ((hi.mul hj).contDiffAt.div hnorm.contDiffAt (pow_ne_zero _ (norm_ne_zero_iff.mpr hξ))))

private theorem regularizedRieszSymbol_hasCompactSupport (n : ℕ) (i j : Fin d) :
    HasCompactSupport (regularizedRieszSymbol n i j) := by
  have hc := (frequencyBump (d := d)).hasCompactSupport.comp_homeomorph
    (Homeomorph.smulOfNeZero (frequencyRadius n)⁻¹ (inv_ne_zero (frequencyRadius_pos n).ne'))
  apply hc.mono
  intro ξ hξ
  change frequencyBump ((frequencyRadius n)⁻¹ • ξ) ≠ 0
  intro hzero
  exact hξ (by simp [regularizedRieszSymbol, frequencyCutoff, hzero])

/-- The truncated symbol is Borel. -/
theorem measurable_regularizedRieszSymbol (n : ℕ) (i j : Fin d) :
    Measurable (regularizedRieszSymbol n i j) :=
  (regularizedRieszSymbol_contDiff n i j).continuous.measurable

/-- Smooth truncation does not increase the bound of one on each entry. -/
theorem norm_regularizedRieszSymbol_le (n : ℕ) (i j : Fin d)
    (ξ : EuclideanSpace ℝ (Fin d)) : ‖regularizedRieszSymbol n i j ξ‖ ≤ 1 := by
  have h₀ : 0 ≤ frequencyCutoff n ξ :=
    mul_nonneg frequencyBump.nonneg (sub_nonneg.mpr frequencyBump.le_one)
  have h₁ : frequencyCutoff n ξ ≤ 1 :=
    (mul_le_mul frequencyBump.le_one (sub_le_self 1 frequencyBump.nonneg)
      (sub_nonneg.mpr frequencyBump.le_one) zero_le_one).trans_eq (one_mul 1)
  rw [regularizedRieszSymbol, Complex.norm_real, norm_mul, Real.norm_of_nonneg h₀]
  exact (mul_le_mul h₁ (norm_euclideanGradientSymbol_entry_le i j ξ) (norm_nonneg _) zero_le_one)
    |>.trans_eq (one_mul 1)

/-- The regularized symbols converge at every frequency, including zero. -/
theorem tendsto_regularizedRieszSymbol (i j : Fin d) (ξ : EuclideanSpace ℝ (Fin d)) :
    Tendsto (fun n => regularizedRieszSymbol n i j ξ) atTop
      (𝓝 (euclideanGradientSymbol ξ i j : ℂ)) := by
  by_cases hξ : ξ = 0
  · simp [hξ, regularizedRieszSymbol, euclideanGradientSymbol_zero]
  · have ht : Tendsto frequencyRadius atTop atTop :=
      tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
    have hs : Tendsto (fun n => (frequencyRadius n)⁻¹ • ξ) atTop (𝓝 0) := by
      simpa only [Function.comp_def, zero_smul] using (tendsto_inv_atTop_zero.comp ht).smul_const ξ
    have he := (frequencyBump (d := d)).eventuallyEq_one.comp_tendsto hs
    have hlarge : ∀ᶠ n in atTop, 2 ≤ frequencyRadius n * ‖ξ‖ :=
      (tendsto_atTop_mono' _ (.of_forall fun _ => le_rfl)
        (ht.atTop_mul_const (norm_pos_iff.mpr hξ))).eventually_ge_atTop 2
    apply tendsto_const_nhds.congr'
    filter_upwards [he, hlarge] with n hsmall hbig
    have hz : frequencyBump (frequencyRadius n • ξ) = 0 := by
      apply frequencyBump.zero_of_le_dist
      rwa [dist_zero_right, norm_smul, Real.norm_of_nonneg (frequencyRadius_pos n).le]
    change frequencyBump ((frequencyRadius n)⁻¹ • ξ) = 1 at hsmall
    simp [regularizedRieszSymbol, frequencyCutoff, hsmall, hz]

private noncomputable def spatialFrequencySymbol (n : ℕ) (i j : Fin d) :
    𝓢(EuclideanSpace ℝ (Fin d), ℂ) :=
  (show HasCompactSupport (fun ξ => regularizedRieszSymbol n i j ((-2 * Real.pi) • ξ)) from
    (regularizedRieszSymbol_hasCompactSupport n i j).comp_homeomorph
      (Homeomorph.smulOfNeZero (-2 * Real.pi) (by nlinarith [Real.pi_pos]))).toSchwartzMap
    ((regularizedRieszSymbol_contDiff n i j).comp (contDiff_id.const_smul _))

/-- A common Euclidean and stationary convolution kernel for the truncated entry. -/
noncomputable def regularizedRieszKernel (n : ℕ) (i j : Fin d) :
    𝓢(EuclideanSpace ℝ (Fin d), ℂ) :=
  𝓕⁻ (spatialFrequencySymbol n i j)

/-- In the spatial Fourier convention the kernel has the same truncated symbol
after converting to the stationary spectral coordinates. -/
theorem fourier_regularizedRieszKernel (n : ℕ) (i j : Fin d) (ξ : EuclideanSpace ℝ (Fin d)) :
    𝓕 (regularizedRieszKernel n i j) ξ = regularizedRieszSymbol n i j ((-2 * Real.pi) • ξ) := by
  rw [regularizedRieszKernel, FourierTransform.fourier_fourierInv_eq]
  rfl

/-- Integrating the kernel against the positive stationary character gives
the truncated symbol with the spectral normalization used by the paper. -/
theorem integral_regularizedRieszKernel_character (n : ℕ) (i j : Fin d)
    (ξ : EuclideanSpace ℝ (Fin d)) :
    (∫ x, regularizedRieszKernel n i j x * innerProbChar x ξ) = regularizedRieszSymbol n i j ξ := by
  let c : ℝ := -2 * Real.pi
  have hc : c ≠ 0 := by dsimp [c]; nlinarith [Real.pi_pos]
  have h := fourier_regularizedRieszKernel n i j (c⁻¹ • ξ)
  change 𝓕 (regularizedRieszKernel n i j) (c⁻¹ • ξ) =
    regularizedRieszSymbol n i j (c • c⁻¹ • ξ) at h
  rw [smul_smul, mul_inv_cancel₀ hc, one_smul, SchwartzMap.fourier_coe, Real.fourier_eq'] at h
  rw [← h]
  apply integral_congr_ae
  refine ae_of_all _ fun x => ?_
  change regularizedRieszKernel n i j x * innerProbChar x ξ =
    Complex.exp (↑(c * ⟪x, c⁻¹ • ξ⟫) * Complex.I) • regularizedRieszKernel n i j x
  rw [innerProbChar_apply, real_inner_smul_right, ← mul_assoc]
  change regularizedRieszKernel n i j x * Complex.exp (↑⟪ξ, x⟫ * Complex.I) =
    Complex.exp (↑((c * c⁻¹) * ⟪x, ξ⟫) * Complex.I) * regularizedRieszKernel n i j x
  rw [mul_inv_cancel₀ hc, one_mul, real_inner_comm ξ x, mul_comm]

end SpontaneousStochasticity.Riesz
