module

public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
public import Mathlib.MeasureTheory.Group.Circle
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Measure.Haar.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Function.L1Space.Integrable

/-! # Angular averaging for a complex scalar -/

public section

namespace SpontaneousStochasticity.Riesz

open MeasureTheory
open scoped ENNReal

private noncomputable def realPartMoment (p : ℝ) : ℝ :=
  ∫ t : Circle, ‖(t : ℂ).re‖ ^ p ∂(Measure.haar : Measure Circle)

private theorem realPartMoment_pos {p : ℝ} (hp : 0 < p) : 0 < realPartMoment p := by
  have hc : Continuous (fun t : Circle => ‖(t : ℂ).re‖ ^ p) :=
    (Complex.continuous_re.comp continuous_subtype_val).norm.rpow_const (fun _ => Or.inr hp.le)
  exact integral_pos_of_integrable_nonneg_nonzero hc (hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    (fun _ => Real.rpow_nonneg (norm_nonneg _) _) (x := (1 : Circle)) (by simp)

private theorem integral_circle_realPart (z : ℂ) {p : ℝ} (hp : 0 < p) :
    (∫ t : Circle, ‖((t : ℂ) * z).re‖ ^ p ∂(Measure.haar : Measure Circle)) =
      ‖z‖ ^ p * realPartMoment p := by
  rcases eq_or_ne z 0 with rfl | hz
  · simp [Real.zero_rpow hp.ne']
  have hn : ‖z‖ ≠ 0 := norm_ne_zero_iff.mpr hz
  let u : Circle := ⟨z / (‖z‖ : ℂ), mem_sphere_zero_iff_norm.mpr (by
    simp [Complex.norm_real, hn])⟩
  have hu : z = (u : ℂ) * (‖z‖ : ℂ) :=
    (div_mul_cancel₀ z (Complex.ofReal_ne_zero.mpr hn)).symm
  calc
    (∫ t : Circle, ‖((t : ℂ) * z).re‖ ^ p ∂(Measure.haar : Measure Circle)) =
        ∫ t : Circle, ‖z‖ ^ p * ‖((t * u : Circle) : ℂ).re‖ ^ p
          ∂(Measure.haar : Measure Circle) := by
      apply integral_congr_ae
      refine Filter.Eventually.of_forall fun t => ?_
      change ‖((t : ℂ) * z).re‖ ^ p = ‖z‖ ^ p * ‖((t * u : Circle) : ℂ).re‖ ^ p
      conv_lhs => rw [hu]
      rw [← mul_assoc, ← Circle.coe_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero,
        norm_mul, norm_norm,
        Real.mul_rpow (norm_nonneg _) (norm_nonneg _), mul_comm]
    _ = ‖z‖ ^ p * realPartMoment p := by
      rw [integral_const_mul, integral_mul_right_eq_self (fun t : Circle => ‖(t : ℂ).re‖ ^ p)]
      rfl

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [SFinite μ]

private theorem integrable_circle_realPart {f : X → ℂ} {p : ℝ} (hp : 0 < p)
    (hf : MemLp f (ENNReal.ofReal p) μ) :
    Integrable (fun z : Circle × X => ‖((z.1 : ℂ) * f z.2).re‖ ^ p)
      ((Measure.haar : Measure Circle).prod μ) := by
  have hm : AEStronglyMeasurable (fun z : Circle × X => ((z.1 : ℂ) * f z.2).re)
      ((Measure.haar : Measure Circle).prod μ) :=
    Complex.continuous_re.comp_aestronglyMeasurable
      ((Circle.measurable_coe.comp measurable_fst).aestronglyMeasurable.mul
        hf.aestronglyMeasurable.comp_snd)
  have hi := hf.integrable_norm_rpow (ENNReal.ofReal_pos.mpr hp).ne' ENNReal.ofReal_ne_top
  rw [ENNReal.toReal_ofReal hp.le] at hi
  refine (hi.comp_snd (Measure.haar : Measure Circle)).mono' (hm.norm.aemeasurable.pow_const p).aestronglyMeasurable (Filter.Eventually.of_forall fun z => ?_)
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
  apply Real.rpow_le_rpow (norm_nonneg _) ?_ hp.le
  exact (Complex.abs_re_le_norm _).trans_eq (by rw [norm_mul, Circle.norm_coe, one_mul])

private theorem integral_circleLp {f : X → ℂ} {p : ℝ} (hp : 0 < p)
    (hf : MemLp f (ENNReal.ofReal p) μ) :
    (∫ t : Circle, (∫ x, ‖((t : ℂ) * f x).re‖ ^ p ∂μ) ∂(Measure.haar : Measure Circle)) =
      (∫ x, ‖f x‖ ^ p ∂μ) * realPartMoment p := by
  rw [integral_integral_swap (integrable_circle_realPart hp hf)]
  simp_rw [integral_circle_realPart _ hp]
  exact integral_mul_const _ _

/-- Uniform real-part bounds over all phases give a complex scalar bound
with the same constant. -/
theorem riesz_lpNorm_le_of_circle_realPart {f g : X → ℂ} {p C : ℝ}
    (hp : 0 < p) (hC : 0 ≤ C) (hf : MemLp f (ENNReal.ofReal p) μ)
    (hg : MemLp g (ENNReal.ofReal p) μ)
    (h : ∀ t : Circle, lpNorm (fun x => ((t : ℂ) * g x).re) (ENNReal.ofReal p) μ ≤
      C * lpNorm (fun x => ((t : ℂ) * f x).re) (ENNReal.ofReal p) μ) :
    lpNorm g (ENNReal.ofReal p) μ ≤ C * lpNorm f (ENNReal.ofReal p) μ := by
  have repr {u : X → ℂ} (hu : MemLp u (ENNReal.ofReal p) μ) :
      lpNorm u (ENNReal.ofReal p) μ = (∫ x, ‖u x‖ ^ p ∂μ) ^ (1 / p) := by
    rw [lpNorm_eq_integral_norm_rpow_toReal (ENNReal.ofReal_pos.mpr hp).ne'
      ENNReal.ofReal_ne_top hu.aestronglyMeasurable, ENNReal.toReal_ofReal hp.le, one_div]
  have phase {u : X → ℂ} (hu : MemLp u (ENNReal.ofReal p) μ) (t : Circle) :
      lpNorm (fun x => ((t : ℂ) * u x).re) (ENNReal.ofReal p) μ =
        (∫ x, ‖((t : ℂ) * u x).re‖ ^ p ∂μ) ^ (1 / p) := by
    have hm := Complex.continuous_re.comp_aestronglyMeasurable
      (hu.aestronglyMeasurable.const_mul (t : ℂ))
    rw [lpNorm_eq_integral_norm_rpow_toReal (ENNReal.ofReal_pos.mpr hp).ne'
      ENNReal.ofReal_ne_top hm, ENNReal.toReal_ofReal hp.le, one_div]
  have hnon {u : X → ℝ} : 0 ≤ ∫ x, ‖u x‖ ^ p ∂μ :=
    integral_nonneg fun _ => Real.rpow_nonneg (norm_nonneg _) _
  have hr (a : ℝ) (ha : 0 ≤ a) : (a ^ (1 / p)) ^ p = a := by
    rw [← Real.rpow_mul ha, one_div, inv_mul_cancel₀ hp.ne', Real.rpow_one]
  have hphase (t : Circle) :
      (∫ x, ‖((t : ℂ) * g x).re‖ ^ p ∂μ) ≤
        C ^ p * (∫ x, ‖((t : ℂ) * f x).re‖ ^ p ∂μ) := by
    have ht := h t
    rw [phase hg t, phase hf t] at ht
    have hpw := Real.rpow_le_rpow (Real.rpow_nonneg hnon _) ht hp.le
    rwa [Real.mul_rpow hC (Real.rpow_nonneg hnon _), hr _ hnon, hr _ hnon] at hpw
  have hi := integral_mono (integrable_circle_realPart hp hg).integral_prod_left
    ((integrable_circle_realPart hp hf).integral_prod_left.const_mul (C ^ p)) hphase
  rw [integral_const_mul, integral_circleLp hp hg, integral_circleLp hp hf, ← mul_assoc] at hi
  have hle := le_of_mul_le_mul_right hi (realPartMoment_pos hp)
  rw [repr hg, repr hf]
  have hpow := Real.rpow_le_rpow (integral_nonneg fun _ => Real.rpow_nonneg (norm_nonneg _) _) hle
    (one_div_nonneg.mpr hp.le)
  rwa [Real.mul_rpow (Real.rpow_nonneg hC _) (integral_nonneg fun _ =>
    Real.rpow_nonneg (norm_nonneg _) _), ← Real.rpow_mul hC, mul_one_div_cancel hp.ne',
    Real.rpow_one] at hpow

end SpontaneousStochasticity.Riesz
