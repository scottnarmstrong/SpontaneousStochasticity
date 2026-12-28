module

public import SpontaneousStochasticity.PathResults.FreeResponse.Mass
import SpontaneousStochasticity.PathResults.FreeResponse.Data
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! # The plane wave, its free evolution, and the localized tests -/

public section

namespace SpontaneousStochasticity.PathResults.FreeResponse

open Homogenization MarkovProcess MeasureTheory Set Gauss Viscous Sharp
open scoped ENNReal NNReal

noncomputable section

variable {d : ℕ} {γ : ℝ}

open Flip Spectrum ProbabilityTheory

variable {R t n l C : ℝ} {χ : Vec d → ℝ}

@[expose] def wave (i : Fin d) (n R : ℝ) (x : Vec d) : ℂ :=
  Complex.exp (Complex.I * ↑(n*x i/R))

@[expose] def forward (i : Fin d) (n R : ℝ) (χ : Vec d → ℝ) (x : Vec d) : ℂ :=
  (χ x : ℂ) * wave i n R x

@[expose] def initial (i : Fin d) (n R : ℝ) (x : Vec d) : ℂ :=
  (density (R^2) x : ℂ) * Complex.exp (-Complex.I * ↑(n*x i/R))

@[expose] def backward (i : Fin d) (n R : ℝ) (χ : Vec d → ℝ) (x : Vec d) : ℂ :=
  (↑(χ x * density (R^2) x) : ℂ) * Complex.exp (-Complex.I * ↑(n*x i/R))

@[expose] def freeHeat (u : ℝ) (f : Wave d) (x : Vec d) :=
  ∫ z, f (x+z) ∂heatLaw d u.toNNReal

theorem freq_bound (hn : n ∈ ({1, 2} : Set ℝ)) (hR : 1 ≤ R) : |n/R| ≤ 2 := by
  rw [abs_div, abs_of_pos (show 0 < R by linarith), div_le_iff₀ (by linarith : 0 < R)]
  rcases hn with rfl | hn
  · norm_num; linarith
  · rw [show n = 2 from hn]; norm_num; linarith

theorem norm_wave (i : Fin d) (n R : ℝ) (x : Vec d) : ‖wave i n R x‖ = 1 := norm_phase _

theorem norm_initial (i : Fin d) (n R : ℝ) (x : Vec d) :
    ‖initial i n R x‖ = density (R^2) x := by
  rw [initial, norm_mul, neg_mul, ← mul_neg, ← Complex.ofReal_neg, norm_phase,
    mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (density_nonneg ..)]

theorem cont_initial (i : Fin d) (n R : ℝ) : ContDiff ℝ (⊤ : ℕ∞) (initial i n R) := by
  unfold initial density gaussianPDFReal
  have hc : ContDiff ℝ (⊤ : ℕ∞) Complex.ofReal := Complex.ofRealCLM.contDiff
  fun_prop

theorem wave_smooth (i : Fin d) (n R : ℝ) : ContDiff ℝ (⊤ : ℕ∞) (wave i n R) := by
  unfold wave
  have hc : ContDiff ℝ (⊤ : ℕ∞) Complex.ofReal := Complex.ofRealCLM.contDiff
  fun_prop

theorem forward_smooth (i : Fin d) (n R : ℝ) (hχ : interiorTest (openCube 0 l) χ) :
    smoothTest (openCube 0 l) (forward i n R χ) := by
  have hs : tsupport (forward i n R χ) ⊆ tsupport χ := by
    apply closure_mono
    intro x hx h
    exact hx (by simp [forward, h])
  refine ⟨?_, IsCompact.of_isClosed_subset hχ.2.1 (isClosed_tsupport _) hs, hs.trans hχ.2.2⟩
  have := hχ.1
  unfold forward wave
  have hc : ContDiff ℝ (⊤ : ℕ∞) Complex.ofReal := Complex.ofRealCLM.contDiff
  fun_prop

theorem backward_smooth (i : Fin d) (n R : ℝ) (hχ : interiorTest (openCube 0 l) χ) :
    smoothTest (openCube 0 l) (backward i n R χ) := by
  have hs : tsupport (backward i n R χ) ⊆ tsupport χ := by
    apply closure_mono
    intro x hx h
    exact hx (by simp [backward, h])
  refine ⟨?_, IsCompact.of_isClosed_subset hχ.2.1 (isClosed_tsupport _) hs, hs.trans hχ.2.2⟩
  have := hχ.1
  unfold backward density gaussianPDFReal
  have hc : ContDiff ℝ (⊤ : ℕ∞) Complex.ofReal := Complex.ofRealCLM.contDiff
  fun_prop

theorem wave_derivative (i : Fin d) (n R : ℝ) (x v : Vec d) :
    fderiv ℝ (wave i n R) x v =
      wave i n R x * (Complex.I * ↑(n*v i/R)) := by
  let L : Vec d →L[ℝ] ℂ := Complex.I • (Complex.ofRealCLM.comp
    ((n/R) • ContinuousLinearMap.proj i))
  have he (y : Vec d) : L y = Complex.I * ↑(n*y i/R) := by
    change Complex.I * (↑(n/R * y i) : ℂ) = _
    rw [div_mul_eq_mul_div]
  have hw : wave i n R = fun y => Complex.exp (L y) := by funext y; rw [he]; rfl
  rw [hw, (L.hasFDerivAt.cexp).fderiv, smul_apply, smul_eq_mul, he v]

theorem wave_lip (i : Fin d) (hn : n ∈ ({1, 2} : Set ℝ)) (hR : 1 ≤ R) (x y : Vec d) :
    ‖wave i n R x - wave i n R y‖ ≤ 2 * ‖x-y‖ := by
  refine convex_univ.norm_image_sub_le_of_norm_fderiv_le
    (fun z _ => (wave_smooth i n R).differentiable (by simp) z)
    (fun z _ => ?_) (mem_univ y) (mem_univ x)
  apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
  intro v
  rw [wave_derivative, norm_mul, norm_wave, one_mul, norm_mul, Complex.norm_I, one_mul,
    Complex.norm_real, ← div_mul_eq_mul_div, norm_mul]
  exact mul_le_mul (freq_bound hn hR) (norm_le_pi_norm v i) (norm_nonneg _) (by norm_num)

theorem forward_lip (i : Fin d) (hn : n ∈ ({1, 2} : Set ℝ)) (hR : 1 ≤ R)
    (hl : 1 ≤ l) (hC : 0 < C) (hχ : interiorTest (openCube 0 l) χ)
    (hb : ∀ x, χ x ∈ Icc (0 : ℝ) 1) (hdχ : ∀ x, ‖fderiv ℝ χ x‖ ≤ C/l)
    (x y : Vec d) : ‖forward i n R χ x - forward i n R χ y‖ ≤ (C+2)*‖x-y‖ := by
  have hxy : ‖χ x - χ y‖ ≤ C * ‖x-y‖ :=
    convex_univ.norm_image_sub_le_of_norm_fderiv_le
      (fun z _ => hχ.1.differentiable (by simp) z)
      (fun z _ => (hdχ z).trans (div_le_self hC.le hl)) (mem_univ y) (mem_univ x)
  rw [forward, forward, add_mul, show (χ x : ℂ) * wave i n R x - χ y * wave i n R y =
      (↑(χ x - χ y) : ℂ) * wave i n R x + χ y * (wave i n R x - wave i n R y)
      by push_cast; ring]
  apply (norm_add_le ..).trans
  rw [norm_mul, norm_wave, mul_one, Complex.norm_real, norm_mul, Complex.norm_real,
    Real.norm_eq_abs (χ y), abs_of_nonneg (hb y).1]
  exact add_le_add hxy ((mul_le_of_le_one_left (norm_nonneg _) (hb y).2).trans
    (wave_lip i hn hR x y))

theorem wave_integrable (i : Fin d) (n R u : ℝ) (x : Vec d) :
    Integrable (fun y => wave i n R (x+y)) (heatLaw d u.toNNReal) :=
  Integrable.of_bound ((wave_smooth i n R).continuous.comp
    (continuous_const.add continuous_id)).aestronglyMeasurable 1
      (ae_of_all _ (fun _ => (norm_wave ..).le))

/-- The angular frequency convention gives exactly the Gaussian
attenuation with no factor of two in the exponent. -/
theorem wave_heat (i : Fin d) (n R : ℝ) {u : ℝ} (hu : 0 ≤ u) :
    freeHeat u (wave i n R) =
      fun x => (Real.exp (-u * (n/R)^2) : ℂ) * wave i n R x := by
  funext x
  have he (y : Vec d) : wave i n R (x+y) = wave i n R x *
      Complex.exp ((↑((n/R) * y i) : ℂ) * Complex.I) := by
    rw [wave, wave, ← Complex.exp_add, Pi.add_apply]
    congr 1
    push_cast
    ring
  unfold freeHeat
  simp_rw [he, integral_const_mul]
  have heval : (heatLaw d u.toNNReal).map (Function.eval i) =
      gaussianReal 0 (2 * u.toNNReal) := by
    rw [heatLaw, Measure.pi_map_eval]
    simp
  have hm : (∫ y : Vec d, Complex.exp ((↑((n/R)*y i) : ℂ) * Complex.I)
      ∂heatLaw d u.toNNReal) = charFun (gaussianReal 0 (2*u.toNNReal)) (n/R) := by
    conv_rhs => rw [← heval, charFun_apply_real, integral_map
      (measurable_pi_apply i).aemeasurable (Continuous.aestronglyMeasurable (by fun_prop))]
    congr 1
    funext y
    push_cast
    rfl
  rw [hm, charFun_gaussianReal, mul_comm, Complex.ofReal_exp]
  have hc : ((2 * u.toNNReal : ℝ≥0) : ℝ) = 2 * u := by simp [Real.coe_toNNReal _ hu]
  rw [hc]
  congr 2
  push_cast
  ring

end

end SpontaneousStochasticity.PathResults.FreeResponse
