module

public import SpontaneousStochasticity.Cellpair.Projection
public import Homogenization.Ambient.HilbertFinite
import Homogenization.Geometry.CubeMetric
import Homogenization.Besov.Poincare.Projection
import Homogenization.Sobolev.FiniteLpExponent
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! # The Hölder estimate for the triadic projection, with its Euclidean constant -/

public section

namespace SpontaneousStochasticity.Cellpair

open Homogenization MeasureTheory Filter
open scoped ENNReal

/-- Euclidean diameter bound for a triadic cell. -/
theorem cellpair_euclidean_diameter_le {d : ℕ} (R : Homogenization.TriadicCube d)
    {x y : Vec d} (hx : x ∈ cubeSet R) (hy : y ∈ cubeSet R) :
    ‖HilbertVec.ofVec (x - y)‖ ≤ Real.sqrt (d : ℝ) * cubeScaleFactor R := by
  have hr : 0 ≤ cubeScaleFactor R := (zpow_pos (by norm_num : (0 : ℝ) < 3) R.scale).le
  have hxy : dist x y ≤ cubeScaleFactor R := by
    have h := dist_triangle_right x y (cubeCenter R)
    rw [cubeScaleFactor_eq_two_mul_cubeRadius]
    exact h.trans (by
      linarith only [Metric.mem_closedBall.mp (cubeSet_subset_closedBall R hx),
        Metric.mem_closedBall.mp (cubeSet_subset_closedBall R hy)])
  have hsq : ‖HilbertVec.ofVec (x - y)‖ ^ 2 ≤ (Real.sqrt (d : ℝ) * cubeScaleFactor R) ^ 2 := by
    rw [HilbertVec.norm_sq_eq_sum_sq, mul_pow, Real.sq_sqrt (Nat.cast_nonneg d)]
    calc
      _ ≤ ∑ _ : Fin d, cubeScaleFactor R ^ 2 := by
        apply Finset.sum_le_sum
        intro i _
        have hi := (dist_pi_le_iff hr).mp hxy i
        rw [Real.dist_eq] at hi
        have hsq := pow_le_pow_left₀ (abs_nonneg _) hi 2
        rw [sq_abs] at hsq
        exact hsq
      _ = _ := by simp
  exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hsq

private theorem cellpair_hilbert_integral_average {d : ℕ} (R : Homogenization.TriadicCube d)
    {F : Vec d → Vec d} (hF : Integrable F (normalizedCubeMeasure R)) :
    (∫ y, HilbertVec.ofVec (F y) ∂normalizedCubeMeasure R) =
      HilbertVec.ofVec (cubeAverageVec R F) := by
  apply HilbertVec.ext
  intro i
  let L : HilbertVec d →L[ℝ] ℝ := (ContinuousLinearMap.proj i).comp
    (HilbertVec.continuousLinearEquivVec d).toContinuousLinearMap
  change L (∫ y, HilbertVec.ofVec (F y) ∂normalizedCubeMeasure R) = cubeAverage R (fun y => F y i)
  change L (∫ y, (HilbertVec.ofVecL d) (F y) ∂normalizedCubeMeasure R) = _
  rw [← L.integral_comp_comm ((HilbertVec.ofVecL d).integrable_comp hF)]
  exact (cubeAverage_eq_integral_normalizedCubeMeasure R (fun y => F y i)).symm

/-- The Hölder oscillation of the projected field is bounded by the
Hölder seminorm times `d^(β/2) r^β`, for cell side `r`. -/
theorem cellpair_projection_essSup_le_holder {d : ℕ}
    (Q : Homogenization.TriadicCube d) (n : ℕ) {F : Vec d → Vec d} {K β : ℝ}
    (hK : 0 ≤ K) (hβ : 0 < β) (hF : MemLp F 2 (volume.restrict (openCubeSet Q)))
    (hholder : ∀ x ∈ openCubeSet Q, ∀ y ∈ openCubeSet Q,
      ‖HilbertVec.ofVec (F x - F y)‖ ≤ K * ‖HilbertVec.ofVec (x - y)‖ ^ β) :
    eLpNorm (fun x => HilbertVec.ofVec (F x - cubeProjectionVec Q n F x)) ⊤
        (volume.restrict (openCubeSet Q)) ≤
      ENNReal.ofReal ((d : ℝ) ^ (β / 2) *
        (cubeScaleFactor Q / (3 : ℝ) ^ n) ^ β * K) := by
  have hpNorm : MemLp (cubeProjectionVec Q n F) 2 (normalizedCubeMeasure Q) :=
    MemLp.of_eval fun i => cubeProjection_memLp Q n 2 (fun x => F x i)
  have hp : MemLp (cubeProjectionVec Q n F) 2 (volume.restrict (openCubeSet Q)) := by
    rw [← cubeBoundedMeasurableDomain_restrictedVolume_eq_restrict_openCubeSet]
    apply (cubeBoundedMeasurableDomain Q).memLp_normalizedVolume_iff 2 _ |>.mp
    rwa [cubeBoundedMeasurableDomain_normalizedVolume_eq_normalizedCubeMeasure]
  have hm : AEStronglyMeasurable (fun x => HilbertVec.ofVec (F x - cubeProjectionVec Q n F x))
      (volume.restrict (openCubeSet Q)) :=
    (HilbertVec.ofVecL d).continuous.comp_aestronglyMeasurable (hF.sub hp).aestronglyMeasurable
  rw [eLpNorm_exponent_top hm, Measure.restrict_congr_set
    (ae_eq_openCubeSet_iUnion_cellpair_descendants Q n)]
  apply eLpNormEssSup_le_of_ae_bound
  apply (ae_restrict_biUnion_finset_iff openCubeSet (descendantsAtDepth Q n) _).mpr
  intro R hR
  filter_upwards [ae_restrict_mem (measurableSet_openCubeSet R)] with x hx
  rw [cubeProjectionVec_eq_cubeAverageVec_of_mem_descendantsAtDepth F hR
    (openCubeSet_subset_cubeSet R hx)]
  have hQR := openCubeSet_subset_of_mem_descendantsAtDepth hR
  have hFR : MemLp F 2 (normalizedCubeMeasure R) := by
    rw [← cubeBoundedMeasurableDomain_normalizedVolume_eq_normalizedCubeMeasure]
    apply (cubeBoundedMeasurableDomain R).memLp_normalizedVolume_iff 2 F |>.mpr
    rw [cubeBoundedMeasurableDomain_restrictedVolume_eq_restrict_openCubeSet]
    exact hF.mono_measure (Measure.restrict_mono hQR le_rfl)
  have hI := hFR.integrable (by norm_num)
  let μ := normalizedCubeMeasure R
  let L := HilbertVec.ofVecL d
  have hμ : μ.real Set.univ = 1 := by
    rw [Measure.real, normalizedCubeMeasure_apply_univ, ENNReal.toReal_one]
  have hconst : (∫ _ : Vec d, L (F x) ∂μ) = L (F x) := by
    rw [integral_const, hμ, one_smul]
  change ‖L (F x - cubeAverageVec R F)‖ ≤ _
  rw [map_sub, show L (cubeAverageVec R F) = ∫ y, L (F y) ∂μ from
    (cellpair_hilbert_integral_average R hI).symm, ← hconst,
    ← integral_sub (f := fun _ => L (F x)) (g := fun y => L (F y))
      (integrable_const _) (L.integrable_comp hI)]
  have hpoint : ∀ᵐ y ∂μ, ‖L (F x) - L (F y)‖ ≤
      K * (Real.sqrt (d : ℝ) * cubeScaleFactor R) ^ β := by
    have hnorm : μ = ENNReal.ofReal ((cubeVolume R)⁻¹) •
        volume.restrict (openCubeSet R) := by
      change normalizedCubeMeasure R = _
      rw [normalizedCubeMeasure, cubeMeasure, volume_restrict_cubeSet_eq_volume_restrict_openCubeSet]
    rw [hnorm]
    apply Measure.ae_smul_measure
    filter_upwards [ae_restrict_mem (measurableSet_openCubeSet R)] with y hy
    rw [← L.map_sub]
    refine (hholder x (hQR hx) y (hQR hy)).trans ?_
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (norm_nonneg _)
      (cellpair_euclidean_diameter_le R (openCubeSet_subset_cubeSet R hx)
        (openCubeSet_subset_cubeSet R hy)) hβ.le) hK
  have hbound := norm_integral_le_of_norm_le_const hpoint
  have hRscale : 0 ≤ cubeScaleFactor R := (zpow_pos (by norm_num : (0 : ℝ) < 3) R.scale).le
  rw [hμ, mul_one, Real.mul_rpow (Real.sqrt_nonneg _) hRscale, Real.sqrt_eq_rpow,
    ← Real.rpow_mul (Nat.cast_nonneg d), show (1 / 2 : ℝ) * β = β / 2 by ring,
    cubeScaleFactor_eq_div_pow_of_mem_descendantsAtDepth hR] at hbound
  simpa only [mul_comm K] using hbound

end SpontaneousStochasticity.Cellpair
