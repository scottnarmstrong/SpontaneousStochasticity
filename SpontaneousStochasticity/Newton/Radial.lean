module

public import SpontaneousStochasticity.Newton.Kernel
import Mathlib.Analysis.SpecialFunctions.Pow.Integral

/-! # Integrals of the radial majorants for the Newtonian kernel -/

public section

open MeasureTheory Set Metric

namespace SpontaneousStochasticity.Newton

variable {d : ℕ}

theorem newton_radial_integrable (hd : 0 < d) {s R : ℝ} (hs : s < 1) :
    IntegrableOn (fun x : EuclideanSpace ℝ (Fin d) => ‖x‖ ^ (1 - d - s)) (ball 0 R) := by
  refine integrableOn_ball_of_norm_le_rpow
    (μ := volume) (C := 1) (α := (d : ℝ) + s - 1)
    (by rwa [finrank_euclideanSpace_fin]) ?_ ?_ ?_
  · rw [finrank_euclideanSpace_fin]
    linarith only [hs]
  · have he : -((d : ℝ) + s - 1) = 1 - d - s := by ring
    exact Filter.Eventually.of_forall fun x => by
      rw [he, one_mul, Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg x) _)]
  · have h : Measurable (fun x : EuclideanSpace ℝ (Fin d) => ‖x‖ ^ (1 - d - s)) := by
      fun_prop
    exact h.aestronglyMeasurable

theorem newton_radial_integral (hd : 0 < d) {s R : ℝ} (hs : s < 1) (hR : 0 < R) :
    (∫ x : EuclideanSpace ℝ (Fin d) in ball 0 R, ‖x‖ ^ (1 - d - s)) =
      newtonSphereArea d * (R ^ (1 - s) / (1 - s)) := by
  let : Nontrivial (EuclideanSpace ℝ (Fin d)) :=
    Module.nontrivial_of_finrank_pos (R := ℝ) (by rwa [finrank_euclideanSpace_fin])
  let g : ℝ → ℝ := fun t => t ^ (1 - d - s)
  calc
    (∫ x : EuclideanSpace ℝ (Fin d) in ball 0 R, g ‖x‖) =
        ∫ x : EuclideanSpace ℝ (Fin d), (Iio R).indicator g ‖x‖ := by
      rw [← integral_indicator measurableSet_ball]
      congr 1
      funext x
      simp only [indicator, mem_ball_zero_iff, mem_Iio]
    _ = newtonSphereArea d * (∫ t in Ioi (0 : ℝ), t ^ (d - 1) * (Iio R).indicator g t) := by
      rw [integral_fun_norm_addHaar volume (indicator (Iio R) g)]
      simp [newtonSphereArea, nsmul_eq_mul, smul_eq_mul, mul_assoc]
    _ = newtonSphereArea d * (∫ t in Ioo (0 : ℝ) R, t ^ (-s)) := by
      congr 1
      rw [← Iio_inter_Ioi, ← Measure.restrict_restrict measurableSet_Iio, ← integral_indicator measurableSet_Iio]
      refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
      by_cases h : t < R
      · simp only [indicator_of_mem (mem_Iio.mpr h), g]
        rw [← Real.rpow_natCast t (d - 1), ← Real.rpow_add ht]
        congr 1
        rw [Nat.cast_sub hd]
        ring
      · simp only [indicator_of_notMem (fun ht' : t ∈ Iio R => h ht'), mul_zero]
    _ = _ := by
      rw [setIntegral_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le hR.le,
        integral_rpow (Or.inl (by linarith only [hs] : -1 < -s)),
        show -s + 1 = 1 - s by ring, Real.zero_rpow (sub_pos.mpr hs).ne', sub_zero]

end SpontaneousStochasticity.Newton
