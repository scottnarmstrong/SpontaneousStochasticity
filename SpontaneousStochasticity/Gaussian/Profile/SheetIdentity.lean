module

public import SpontaneousStochasticity.Gaussian.Profile.SheetInversion
import Mathlib.MeasureTheory.Integral.Prod

/-! # The Brownian-sheet representation of the translated test-profile pairing -/

public section

namespace SpontaneousStochasticity.Gaussian

open Homogenization MeasureTheory Function Set Filter
open scoped InnerProductSpace

private theorem integrable_profile_sheet_product {d : ℕ} {psi : Vec d → ℝ}
    (hpsi : IsShellProfile d psi) (x : Vec d) (f : Lp ℝ 2 (volume : Measure (Vec d))) :
    Integrable (fun p : Vec d × Vec d => profileMixedDerivative psi (x - p.1) *
      sheetKernel p.1 p.2 * f p.2) (volume.prod volume) := by
  let g : Vec d → ℝ := fun w => profileMixedDerivative psi (x - w)
  have hg : Continuous g := (contDiff_profileMixedDerivative hpsi.smooth).continuous.comp
    (continuous_const.sub continuous_id)
  have hc : HasCompactSupport g := ((hasCompactSupport_profileMixedDerivative
    (hasCompactSupport_shellProfile hpsi)).comp_homeomorph (Homeomorph.subLeft x))
  obtain ⟨r, hr⟩ := (show IsCompact (tsupport g) from hc).isBounded.subset_closedBall (0 : Vec d)
  let B := Metric.closedBall (0 : Vec d) (max r 0)
  have hB : IsCompact B := isCompact_closedBall _ _
  have : IsFiniteMeasure ((volume : Measure (Vec d)).restrict B) :=
    isFiniteMeasure_restrict.mpr hB.measure_lt_top.ne
  have hf : IntegrableOn (fun u => ‖f u‖) B volume :=
    (MemLp.integrable (by norm_num) ((Lp.memLp f).restrict B)).norm
  have hi : Integrable (fun p : Vec d × Vec d => ‖g p.1‖ *
      B.indicator (fun u => ‖f u‖) p.2) (volume.prod volume) :=
    (hg.integrable_of_hasCompactSupport hc).norm.mul_prod ((integrable_indicator_iff hB.isClosed.measurableSet).mpr hf)
  have hm : Measurable (fun p : Vec d × Vec d => g p.1 * sheetKernel p.1 p.2 * f p.2) :=
    ((hg.measurable.comp measurable_fst).mul measurable_sheetKernel).mul
      ((Lp.stronglyMeasurable f).measurable.comp measurable_snd)
  apply hi.mono' hm.aestronglyMeasurable
  refine ae_of_all _ fun ⟨w, u⟩ => ?_
  by_cases hu : u ∈ B
  · rw [indicator_of_mem hu, norm_mul, norm_mul, Real.norm_eq_abs (sheetKernel w u)]
    exact mul_le_mul_of_nonneg_right
      (mul_le_of_le_one_right (norm_nonneg _) (abs_sheetKernel_le_one w u)) (norm_nonneg _)
  · rw [indicator_of_notMem hu, mul_zero]
    by_cases hw : g w = 0
    · simp [hw]
    have hwr : ‖w‖ ≤ max r 0 :=
      (by simpa only [Metric.mem_closedBall, dist_zero_right] using hr (subset_tsupport g hw) :
        ‖w‖ ≤ r).trans (le_max_left _ _)
    have hcoord : ∃ i : Fin d, max r 0 < ‖u i‖ := by
      by_contra! hall
      exact hu (by simpa only [B, Metric.mem_closedBall, dist_zero_right] using
        (pi_norm_le_iff_of_nonneg (le_max_right r 0)).mpr hall)
    obtain ⟨i, hi⟩ := hcoord
    have hwu : |w i| < |u i| := by
      simpa only [Real.norm_eq_abs] using ((norm_le_pi_norm w i).trans hwr).trans_lt hi
    simp [sheetKernel_eq_zero_of_abs_lt i hwu]

/-- Pairing a translated profile with any square-integrable test equals the mixed-derivative
convolution of the corresponding sheet pairings. -/
theorem inner_profile_eq_integral_sheet {d : ℕ} {psi : Vec d → ℝ}
    (hpsi : IsShellProfile d psi) (f : Lp ℝ 2 (volume : Measure (Vec d))) (x : Vec d) :
    ⟪profileTranslateLp hpsi x, f⟫_ℝ =
      ∫ w, profileMixedDerivative psi (x - w) * ⟪sheetKernelLp w, f⟫_ℝ := by
  have hprofile : ⟪profileTranslateLp hpsi x, f⟫_ℝ = ∫ u, psi (x - u) * f u := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [profileTranslateLp_coeFn hpsi x] with u hu
    simp [hu, mul_comm]
  have hsheet (w : Vec d) : ⟪sheetKernelLp w, f⟫_ℝ = ∫ u, sheetKernel w u * f u := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [sheetKernelLp_coeFn w] with u hu
    simp [hu, mul_comm]
  symm
  calc
    _ = ∫ w, ∫ u, profileMixedDerivative psi (x - w) * sheetKernel w u * f u := by
      simp_rw [hsheet, ← integral_const_mul, mul_assoc]
    _ = ∫ u, ∫ w, profileMixedDerivative psi (x - w) * sheetKernel w u * f u :=
      integral_integral_swap (integrable_profile_sheet_product hpsi x f)
    _ = _ := by
      simp_rw [integral_mul_const, integral_profileMixedDerivative_sheetKernel hpsi.smooth
        (hasCompactSupport_shellProfile hpsi), hprofile]

end SpontaneousStochasticity.Gaussian
