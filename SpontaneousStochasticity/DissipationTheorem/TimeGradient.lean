module

public import SpontaneousStochasticity.Statements.Defs.ScalarGradient
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-! # Time integration in the scalar energy class -/

public section

namespace SpontaneousStochasticity.DissipationTheorem

open Homogenization MeasureTheory Set
open scoped ENNReal NNReal

/-- The time-dependent spatial gradient is in L² on the integration interval.
The distinction between the open and half-open intervals is a null endpoint. -/
theorem dissipation_gradient_memLp {d : ℕ} (D : ScalarGradient d) (s : ℝ≥0)
    (hs : 0 < s) : MemLp D.1 2 (volume.restrict (Ioc (0 : ℝ) (s : ℝ))) := by
  have he : (volume : Measure ℝ).restrict (Ioc 0 (s : ℝ)) =
      volume.restrict (Ioo 0 (s : ℝ)) :=
    Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm
  rw [he]
  exact D.2 s hs

/-- Cauchy–Schwarz bounds the squared gradient norm of the time primitive,
with the exact factor given by the time interval length. -/
theorem dissipation_timeGradient_sq_le {d : ℕ} (D : ScalarGradient d) (s : ℝ≥0)
    (hs : 0 < s) :
    ‖∫ t in (0 : ℝ)..(s : ℝ), D.1 t‖ ^ 2 ≤
      (s : ℝ) * (∫ t in (0 : ℝ)..(s : ℝ), ‖D.1 t‖ ^ 2) := by
  let G := D.1
  let μ : Measure ℝ := volume.restrict (Ioc (0 : ℝ) (s : ℝ))
  have hs₀ : (0 : ℝ) ≤ (s : ℝ) := s.property
  have hD : MemLp G 2 μ := dissipation_gradient_memLp D s hs
  have hconj : (2 : ℝ).HolderConjugate 2 := by norm_num [Real.holderConjugate_iff]
  have h2 : ENNReal.ofReal (2 : ℝ) = 2 := by norm_num
  have hD' : MemLp (fun t => ‖G t‖) (ENNReal.ofReal (2 : ℝ)) μ := by rw [h2]; exact hD.norm
  have h1 : MemLp (fun _ : ℝ => (1 : ℝ)) (ENNReal.ofReal (2 : ℝ)) μ := memLp_const _
  have h := integral_mul_norm_le_Lp_mul_Lq hconj hD' h1
  have hone : μ.real univ = (s : ℝ) := by
    rw [show μ = volume.restrict (Ioc (0 : ℝ) (s : ℝ)) from rfl,
      measureReal_restrict_apply_univ, measureReal_def, Real.volume_Ioc, sub_zero, ENNReal.toReal_ofReal hs₀]
  simp only [norm_norm, norm_one, mul_one, Real.one_rpow, integral_const, smul_eq_mul, hone,
    ← Real.sqrt_eq_rpow] at h
  have hcs : (∫ t, ‖G t‖ ∂μ) ≤
      Real.sqrt (∫ t, ‖G t‖ ^ 2 ∂μ) * Real.sqrt (s : ℝ) := by
    simpa only [show (2 : ℝ) = (2 : ℕ) by norm_num, Real.rpow_natCast, mul_one] using h
  have hnonneg : 0 ≤ ∫ t, ‖G t‖ ^ 2 ∂μ := integral_nonneg fun _ => sq_nonneg _
  have hnorm := (norm_integral_le_integral_norm (μ := μ) G).trans hcs
  calc
    ‖∫ t in (0 : ℝ)..(s : ℝ), D.1 t‖ ^ 2 = ‖∫ t, G t ∂μ‖ ^ 2 := by
      exact congrArg (fun u => ‖u‖ ^ 2) (intervalIntegral.integral_of_le hs₀)
    _ ≤ (Real.sqrt (∫ t, ‖G t‖ ^ 2 ∂μ) * Real.sqrt (s : ℝ)) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hnorm 2
    _ = (s : ℝ) * (∫ t in (0 : ℝ)..(s : ℝ), ‖D.1 t‖ ^ 2) := by
      rw [mul_pow, Real.sq_sqrt hnonneg, Real.sq_sqrt hs₀, mul_comm]
      exact congrArg ((s : ℝ) * ·) (intervalIntegral.integral_of_le hs₀).symm

end SpontaneousStochasticity.DissipationTheorem
