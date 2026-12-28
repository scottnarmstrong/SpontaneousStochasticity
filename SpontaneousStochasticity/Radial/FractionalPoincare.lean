module

public import Homogenization.Sobolev.Fractional.EuclideanGagliardoCoordinateBridgeP
import Algsuperdiff.Section4.Provider.Regularity.FractionalPoincare
import SpontaneousStochasticity.BlockDuality.OpenCube
import SpontaneousStochasticity.Classical.CubeGeometry

/-! # The centered L² consequence of ABK (C.5) at order 3/8 -/

public section

namespace SpontaneousStochasticity.Radial

open Homogenization MeasureTheory
open Algsuperdiff.Section4.Support Algsuperdiff.Section4.Provider.Regularity
open scoped ENNReal

/-- The order-`s` seminorm controls the normalized L² fluctuation of a cube
load. The metric comparison contributes a dimensional constant at p = 2. -/
theorem radial_fractional_poincare_centered {d : ℕ} [NeZero d] (k : ℤ) (s : FractionalOrder)
    {g : Vec d → Vec d}
    (hg : MemLp (fun x => HilbertVec.ofVec (g x)) 2 (normalizedCubeMeasure (originCube d k))) :
    let μ := normalizedCubeMeasure (originCube d k)
    eLpNorm (fun x => HilbertVec.ofVec (g x) - ∫ y, HilbertVec.ofVec (g y) ∂μ) 2 μ ≤
      (cubeEuclideanWspMetricComparisonConstant d FiniteLpExponent.two) ^ (1 / 2 : ℝ) *
        ENNReal.ofReal (Real.rpow ((3 : ℝ) ^ k) s.1) *
        cubeEuclideanWspESeminorm (originCube d k) s FiniteLpExponent.two g := by
  let Q := originCube d k
  let r := (3 : ℝ) ^ k
  let U := openCube (0 : Vec d) r
  let f := fun x => HilbertVec.ofVec (g x)
  have hr : 0 < r := by dsimp [r]; positivity
  have hU : U = openCubeSet Q := BlockDuality.block_openCube_origin k
  have hUm : MeasurableSet U := hU ▸ measurableSet_openCubeSet Q
  have hvol : volume U = ENNReal.ofReal (r ^ d) := Classical.volume_openCube_side _ hr
  have hp : 0 < volume U := by rw [hvol]; exact ENNReal.ofReal_pos.mpr (pow_pos hr d)
  have ht : volume U ≠ ⊤ := by rw [hvol]; exact ENNReal.ofReal_ne_top
  have : IsFiniteMeasure (volume.restrict U) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact ht.lt_top⟩
  have hfLp : MemLp f 2 (volume.restrict U) :=
    (BlockDuality.block_memLp_normalized_origin_iff k g).1 hg
  have hf : Integrable f (volume.restrict U) := hfLp.integrable (by norm_num)
  have hdiam (x : Vec d) (hx : x ∈ U) (y : Vec d) (hy : y ∈ U) : dist x y ≤ r := by
    change x ∈ openCube _ _ at hx
    change y ∈ openCube _ _ at hy
    rw [Classical.openCube_eq_supBall _ hr, Metric.mem_ball] at hx hy
    have h := dist_triangle x 0 y
    rw [dist_comm (0 : Vec d) y] at h
    linarith
  have hP := eLpNorm_sub_integral_le_normalizedGagliardoESeminormOn
    hUm hp ht s.2.1.le hdiam hf
  have hm : normalizedVolumeMeasureOn U = normalizedCubeMeasure Q :=
    (BlockDuality.block_normalized_origin_eq_openCube k).symm
  have hG : normalizedGagliardoMeasureOn U = Gagliardo.gagliardoCubeMeasure Q := by
    rw [normalizedGagliardoMeasureOn_def, hm, hU, Gagliardo.gagliardoCubeMeasure,
      cubeMeasure, volume_restrict_cubeSet_eq_volume_restrict_openCubeSet]
  have hk : Gagliardo.gagliardoKernel s.1 2 f =
      cubeAmbientHilbertWspKernel s FiniteLpExponent.two g := by
    funext x
    simp only [Gagliardo.gagliardoKernel, Gagliardo.kernelExponent, FiniteLpExponent.two_exponent,
      cubeAmbientHilbertWspKernel_apply, f, ENNReal.toReal_ofNat]
    rfl
  have hkmeas : AEStronglyMeasurable (cubeAmbientHilbertWspKernel s FiniteLpExponent.two g)
      (Gagliardo.gagliardoCubeMeasure Q) := by
    rw [← hG, normalizedGagliardoMeasureOn_eq_smul_prod hp ht, hm, ← hk]
    apply AEStronglyMeasurable.smul_measure
    exact ((measurable_dist.pow measurable_const).aestronglyMeasurable).smul
      (hg.aestronglyMeasurable.comp_fst.sub hg.aestronglyMeasurable.comp_snd)
  have hmetric := cubeAmbientHilbertWspESeminorm_rpow_le_metricComparisonConstant_mul
    Q s FiniteLpExponent.two g hkmeas
  simp only [FiniteLpExponent.two_exponent, ENNReal.toReal_ofNat] at hmetric
  have hroot := ENNReal.rpow_le_rpow hmetric (by norm_num : 0 ≤ (1 / 2 : ℝ))
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : 0 ≤ (1 / 2 : ℝ)),
    ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
    show (2 : ℝ) * (1 / 2) = 1 by norm_num, ENNReal.rpow_one, ENNReal.rpow_one] at hroot
  have hscale : r ^ (s.1 + (d : ℝ) / 2) / Real.sqrt ((volume U).toReal) = Real.rpow r s.1 := by
    rw [hvol, ENNReal.toReal_ofReal (pow_nonneg hr.le _), Real.sqrt_eq_rpow,
      ← Real.rpow_natCast, ← Real.rpow_mul hr.le, Real.rpow_add hr, div_eq_mul_inv]
    rw [show (d : ℝ) * (1 / 2) = (d : ℝ) / 2 by ring, mul_assoc,
      mul_inv_cancel₀ (Real.rpow_pos_of_pos hr _).ne', mul_one]
    rfl
  rw [hm, hscale, normalizedGagliardoESeminormOn_def, hG, hk] at hP
  change _ ≤ ENNReal.ofReal (Real.rpow r s.1) *
    cubeAmbientHilbertWspESeminorm Q s FiniteLpExponent.two g at hP
  refine hP.trans ?_
  rw [mul_comm _ (ENNReal.ofReal (Real.rpow r s.1)), mul_assoc]
  exact mul_le_mul_right hroot _

end SpontaneousStochasticity.Radial
