module

public import SpontaneousStochasticity.FractionalNecas.CubeDual
import Homogenization.Sobolev.Fractional.ContinuousInterpolation.UnitCubeGeometry
import Homogenization.Sobolev.Fractional.EuclideanWspLpMembership

/-!
# Physical normalization of the fractional test norm

The pulled-back norm equals the normalized L² term plus the physical
Slobodeckij seminorm, with volume normalization in the first variable only.
-/

public section

namespace SpontaneousStochasticity.FractionalNecas

open Homogenization MeasureTheory
open scoped ENNReal

noncomputable section

private theorem necas_cube_dist_affine {d : ℕ} (z : Vec d) {r : ℝ} (hr : 0 < r)
    (x y : Vec d) :
    euclideanDist (necasCubeAffine z r x) (necasCubeAffine z r y) = r * euclideanDist x y := by
  simp only [necas_cube_affine_apply, euclideanDist, add_sub_add_right_eq_sub,
    ← smul_sub, euclideanNorm_smul, abs_of_pos hr]

private theorem necas_cube_kernel_affine {d : ℕ} (s : FractionalOrder) (z : Vec d)
    {r : ℝ} (hr : 0 < r) (g : Vec d → Vec d) :
    (cubeEuclideanWspKernel s FiniteLpExponent.two g ∘
        Prod.map (necasCubeAffine z r) (necasCubeAffine z r)) =
      (r ^ (-(s.1 + (d : ℝ) / 2))) •
        cubeEuclideanWspKernel s FiniteLpExponent.two (g ∘ necasCubeAffine z r) := by
  funext xy
  simp only [Function.comp_apply, Prod.map_fst, Prod.map_snd, Pi.smul_apply,
    cubeEuclideanWspKernel_apply, FiniteLpExponent.two_exponent, ENNReal.toReal_ofNat,
    necas_cube_dist_affine z hr, Real.mul_rpow hr.le (euclideanDist_nonneg _ _), smul_smul]

private theorem necas_cube_kernel_measurable {d : ℕ} (s : FractionalOrder)
    {g : Vec d → Vec d} (hg : Measurable g) :
    Measurable (cubeEuclideanWspKernel s FiniteLpExponent.two g) := by
  have hd : Continuous (fun xy : Vec d × Vec d => euclideanDist xy.1 xy.2) := by
    have hh : Continuous (fun xy : Vec d × Vec d => HilbertVec.ofVec (xy.1 - xy.2)) :=
      (HilbertVec.ofVecL d).continuous.comp (continuous_fst.sub continuous_snd)
    simpa only [euclideanDist, euclideanNorm_eq_norm_ofVec] using hh.norm
  exact (hd.measurable.pow_const _).smul
    ((HilbertVec.ofVecL d).continuous.measurable.comp
      ((hg.comp measurable_fst).sub (hg.comp measurable_snd)))

private theorem necas_cube_gagliardo_measure {d : ℕ} (z : Vec d) {r : ℝ} (hr : 0 < r) :
    (necasCubeMeasure z r).prod (volume.restrict (openCube z r)) =
      ENNReal.ofReal (r ^ d) • (necasCubeMeasure z r).prod (necasCubeMeasure z r) := by
  have hrpow : 0 < r ^ d := pow_pos hr d
  have hre : volume.restrict (openCube z r) =
      ENNReal.ofReal (r ^ d) • necasCubeMeasure z r := by
    rw [necas_cube_measure_eq_restrict z hr, smul_smul, ← ENNReal.ofReal_mul hrpow.le,
      mul_inv_cancel₀ hrpow.ne', ENNReal.ofReal_one, one_smul]
  have hT := necas_cube_affine_measurePreserving z r
  let : IsProbabilityMeasure (necasCubeMeasure z r) := ⟨by
    rw [← hT.map_eq, Measure.map_apply hT.measurable MeasurableSet.univ, Set.preimage_univ]
    exact normalizedCubeMeasure_apply_univ _⟩
  conv_lhs => rw [hre]
  exact Measure.prod_smul_right _

private theorem necas_unit_gagliardo_measure (d : ℕ) :
    Gagliardo.gagliardoCubeMeasure (originCube d 0) =
      (normalizedCubeMeasure (originCube d 0)).prod (normalizedCubeMeasure (originCube d 0)) := by
  unfold Gagliardo.gagliardoCubeMeasure
  congr 1
  simp only [normalizedCubeMeasure, cubeVolume_originCube_zero, inv_one, ENNReal.ofReal_one, one_smul]

private theorem necas_cube_eseminorm_eq_pullback {d : ℕ} (s : FractionalOrder)
    (z : Vec d) {r : ℝ} (hr : 0 < r) {g : Vec d → Vec d} (hg : Measurable g) :
    eLpNorm (cubeEuclideanWspKernel s FiniteLpExponent.two g) 2
        ((necasCubeMeasure z r).prod (volume.restrict (openCube z r))) =
      (ENNReal.ofReal r) ^ (-s.1) *
        cubeEuclideanWspESeminorm (originCube d 0) s FiniteLpExponent.two
          (g ∘ necasCubeAffine z r) := by
  let μ := normalizedCubeMeasure (originCube d 0)
  let ν := necasCubeMeasure z r
  let T := necasCubeAffine z r
  have hT : MeasurePreserving T μ ν := necas_cube_affine_measurePreserving z r
  have hp : MeasurePreserving (Prod.map T T) (μ.prod μ) (ν.prod ν) :=
    ⟨hT.measurable.prodMap hT.measurable, by
      rw [← Measure.map_prod_map μ μ hT.measurable hT.measurable, hT.map_eq]⟩
  rw [necas_cube_gagliardo_measure z hr,
    eLpNorm_smul_measure_of_ne_zero_of_ne_top (by norm_num) (by norm_num),
    ← eLpNorm_comp_measurePreserving (necas_cube_kernel_measurable s hg).aestronglyMeasurable hp,
    necas_cube_kernel_affine s z hr, eLpNorm_const_smul,
    cubeEuclideanWspESeminorm, necas_unit_gagliardo_measure]
  norm_num only [FiniteLpExponent.two_exponent, ENNReal.toReal_div, ENNReal.toReal_one,
    ENNReal.toReal_ofNat, one_div, smul_eq_mul]
  have hscale : (ENNReal.ofReal (r ^ d)) ^ ((2 : ℝ)⁻¹) *
        ‖(r ^ (-(s.1 + (d : ℝ) / 2)))‖ₑ = (ENNReal.ofReal r) ^ (-s.1) := by
    rw [Real.enorm_eq_ofReal (Real.rpow_nonneg hr.le _), ← ENNReal.ofReal_rpow_of_pos hr,
      ENNReal.ofReal_pow hr.le, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul,
      ← ENNReal.rpow_add _ _ (ENNReal.ofReal_ne_zero_iff.mpr hr) ENNReal.ofReal_ne_top]
    congr 1
    ring
  rw [ENNReal.toReal_inv, ENNReal.toReal_ofNat, ← mul_assoc, hscale]

/-- The physical additive test norm is the normalized L² term weighted by
r^(-s) plus the physical Slobodeckij seminorm. -/
theorem necas_cube_test_enorm_eq_physical {d : ℕ} (s : FractionalOrder)
    (z : Vec d) {r : ℝ} (hr : 0 < r) {g : Vec d → Vec d} (hg : Measurable g)
    (hL : MemLp (fun x => HilbertVec.ofVec (g x)) 2 (necasCubeMeasure z r)) :
    necasCubeTestENorm s z r g =
      (ENNReal.ofReal r) ^ (-s.1) *
        eLpNorm (fun x => HilbertVec.ofVec (g x)) 2 (necasCubeMeasure z r) +
      eLpNorm (cubeEuclideanWspKernel s FiniteLpExponent.two g) 2
        ((necasCubeMeasure z r).prod (volume.restrict (openCube z r))) := by
  have hnorm : eLpNorm (fun x => HilbertVec.ofVec ((g ∘ necasCubeAffine z r) x)) 2
      (normalizedCubeMeasure (originCube d 0)) =
      eLpNorm (fun x => HilbertVec.ofVec (g x)) 2 (necasCubeMeasure z r) :=
    eLpNorm_comp_measurePreserving hL.aestronglyMeasurable (necas_cube_affine_measurePreserving z r)
  unfold necasCubeTestENorm necasUnitTestENorm
  rw [necas_unit_euclideanLpENorm_eq _ (g ∘ necasCubeAffine z r) (hL.comp_measurePreserving
      (necas_cube_affine_measurePreserving z r)), mul_add,
    hnorm, necas_cube_eseminorm_eq_pullback s z hr hg]

end

end SpontaneousStochasticity.FractionalNecas
