module

public import Homogenization.Sobolev.Fractional.EuclideanWsp
public import Algsuperdiff.Section4.Provider.Regularity.HolderGagliardoRadial
import Algsuperdiff.Section4.Provider.Regularity.StepFourSeminormComparisons
import Homogenization.Sobolev.Fractional.ContinuousInterpolation.UnitCubeGeometry
import Algsuperdiff.StochasticProcess.Common.Regularity.Ported.Carrier
import Mathlib.Tactic.Linarith

/-! # Half-order load seminorm on the outer cube -/

public section

namespace SpontaneousStochasticity.Iterate

open Homogenization MeasureTheory Filter Set
open Algsuperdiff.Section4.Provider.Regularity
open scoped ENNReal

private theorem rate_half_kernel {d : ℕ} (F : Vec d → Vec d) {x y : Vec d}
    {K : ℝ} (hK : 0 ≤ K)
    (hF : ‖HilbertVec.ofVec (F x - F y)‖ ≤ K * euclideanDist x y ^ (3 / 4 : ℝ))
    (hd : 1 ≤ d) :
    ‖cubeEuclideanWspKernel ⟨1 / 2, by norm_num⟩ FiniteLpExponent.two F (x, y)‖ₑ ^ (2 : ℝ) ≤
      ENNReal.ofReal (K ^ 2) * ENNReal.ofReal (dist x y ^ (-((d : ℝ) - 1 / 2))) := by
  by_cases hxy : x = y
  · subst y
    rw [← ofReal_norm, norm_cubeEuclideanWspKernel]
    simp
  have hx : 0 < dist x y := dist_pos.mpr hxy
  have he := hx.trans_le (dist_le_euclideanDist x y)
  let b := (d : ℝ) - 1 / 2
  have hb : 0 ≤ b := by
    have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
    dsimp [b]
    linarith
  have hh : ‖cubeEuclideanWspKernel ⟨1 / 2, by norm_num⟩ FiniteLpExponent.two F (x, y)‖ ≤
      K * euclideanDist x y ^ (-b / 2) := by
    rw [norm_cubeEuclideanWspKernel]
    change euclideanDist x y ^ (-(1 / 2 + (d : ℝ) / (2 : ℝ≥0∞).toReal)) *
      euclideanNorm (F x - F y) ≤ _
    rw [ENNReal.toReal_ofNat, euclideanNorm_eq_norm_ofVec]
    calc
      _ ≤ euclideanDist x y ^ (-(1 / 2 + (d : ℝ) / 2)) *
          (K * euclideanDist x y ^ (3 / 4 : ℝ)) :=
        mul_le_mul_of_nonneg_left hF (Real.rpow_nonneg he.le _)
      _ = _ := by
        rw [mul_left_comm, ← Real.rpow_add he]
        congr 2
        dsimp only [b]
        ring
  have hp := Real.rpow_le_rpow_of_nonpos hx (dist_le_euclideanDist x y)
    (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hb) (by norm_num : (0 : ℝ) ≤ 2))
  have hh' := hh.trans (mul_le_mul_of_nonneg_left hp hK)
  rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num),
    Real.rpow_two, ← ENNReal.ofReal_mul (sq_nonneg K)]
  apply ENNReal.ofReal_le_ofReal
  calc
    _ ≤ (K * dist x y ^ (-b / 2)) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hh' 2
    _ = _ := by
      rw [mul_pow, ← Real.rpow_mul_natCast hx.le]
      congr 2
      push_cast
      ring

/-- A three-quarter Hölder load on the outer cube has the half-order
fractional seminorm used by the quarter-exponent Caccioppoli estimate. -/
theorem rate_halfOrder_load {d : ℕ} (hd : 1 ≤ d) (m : ℤ)
    (F : Vec d → Vec d) {K : ℝ} (hK : 0 ≤ K)
    (hcont : ContinuousOn F (openCubeSet (originCube d m)))
    (hF : ∀ x ∈ openCubeSet (originCube d m), ∀ y ∈ openCubeSet (originCube d m),
      ‖HilbertVec.ofVec (F x - F y)‖ ≤ K * euclideanDist x y ^ (3 / 4 : ℝ)) :
    let Q := originCube d m
    let s : FractionalOrder := ⟨1 / 2, by norm_num⟩
    MemCubeEuclideanWsp Q s FiniteLpExponent.two F ∧
      cubeEuclideanWspESeminorm Q s FiniteLpExponent.two F ≤
        ENNReal.ofReal (K * Real.sqrt (radialKernelConst d ((d : ℝ) - 1 / 2)) *
          (3 : ℝ) ^ ((m : ℝ) / 4)) := by
  intro Q s
  let U := openCubeSet Q
  let R : ℝ := (3 : ℝ) ^ m
  let b := (d : ℝ) - 1 / 2
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hb₀ : 0 < b := by dsimp [b]; linarith
  have hb₁ : b < (d : ℝ) := by dsimp [b]; linarith
  have hc : 0 < radialKernelConst d b := radialKernelConst_pos hb₁
  have hR : 0 < R := zpow_pos (by norm_num) _
  let f := cubeEuclideanWspKernel s FiniteLpExponent.two F
  have hU : MeasurableSet U := (isOpen_openCubeSet Q).measurableSet
  have hvol : cubeMeasure Q = volume.restrict U :=
    volume_restrict_cubeSet_eq_volume_restrict_openCubeSet Q
  have hμ : Gagliardo.gagliardoCubeMeasure Q =
      ENNReal.ofReal (cubeVolume Q)⁻¹ • (volume.prod volume).restrict (U ×ˢ U) := by
    rw [Gagliardo.gagliardoCubeMeasure, normalizedCubeMeasure, hvol, Measure.prod_smul_left,
      Measure.prod_restrict]
  have hdiff : Continuous (fun z : Vec d × Vec d => euclideanDist z.1 z.2) := by
    simp only [euclideanDist_eq_norm_sub_ofVec]
    exact (((HilbertVec.continuousLinearEquivVec d).symm.continuous.comp continuous_fst).sub
      ((HilbertVec.continuousLinearEquivVec d).symm.continuous.comp continuous_snd)).norm
  have hvec : ContinuousOn (fun z : Vec d × Vec d => HilbertVec.ofVec (F z.1 - F z.2))
      (U ×ˢ U) :=
    (HilbertVec.continuousLinearEquivVec d).symm.continuous.comp_continuousOn
      ((hcont.comp continuous_fst.continuousOn fun _ hz => hz.1).sub
        (hcont.comp continuous_snd.continuousOn fun _ hz => hz.2))
  have hm : AEStronglyMeasurable f ((volume.prod volume).restrict (U ×ˢ U)) :=
    (hdiff.measurable.pow measurable_const).aestronglyMeasurable.smul
      (hvec.aestronglyMeasurable (hU.prod hU))
  have hfm : AEStronglyMeasurable f (Gagliardo.gagliardoCubeMeasure Q) :=
    hμ ▸ hm.smul_measure _
  have he : cubeEuclideanWspESeminorm Q s FiniteLpExponent.two F =
      (∫⁻ z, ‖f z‖ₑ ^ (2 : ℝ) ∂Gagliardo.gagliardoCubeMeasure Q) ^ (1 / 2 : ℝ) := by
    rw [cubeEuclideanWspESeminorm_eq_lintegral Q s FiniteLpExponent.two F hfm]
    rw [show FiniteLpExponent.two.exponent.toReal = 2 from ENNReal.toReal_ofNat 2]
  let B := ENNReal.ofReal (K ^ 2) * ENNReal.ofReal (radialKernelConst d b * (R ^ d * R ^ (-b)))
  have hbnd : (∫⁻ z, ‖f z‖ₑ ^ (2 : ℝ) ∂Gagliardo.gagliardoCubeMeasure Q) ≤ B := by
    rw [Gagliardo.gagliardoCubeMeasure, hvol, lintegral_prod _ (by
      have hh := hfm.enorm.pow_const (2 : ℝ)
      rwa [Gagliardo.gagliardoCubeMeasure, hvol] at hh)]
    calc
      _ ≤ (∫⁻ _ : Vec d, B ∂normalizedCubeMeasure Q) := by
        apply lintegral_mono_ae
        have hmem : ∀ᵐ x ∂normalizedCubeMeasure Q, x ∈ U := by
          rw [normalizedCubeMeasure, hvol]
          exact Measure.ae_smul_measure (ae_restrict_mem hU) _
        filter_upwards [hmem] with x hx
        calc
          _ ≤ ∫⁻ y in U, ENNReal.ofReal (K ^ 2) *
              ENNReal.ofReal (dist x y ^ (-b)) ∂volume := by
            apply setLIntegral_mono' hU
            exact fun y hy => rate_half_kernel F hK (hF x hx y hy) hd
          _ ≤ B := by
            have hmeas : Measurable (fun y : Vec d => ENNReal.ofReal (dist x y ^ (-b))) :=
              ((continuous_const.dist continuous_id).measurable.pow measurable_const).ennreal_ofReal
            rw [lintegral_const_mul _ hmeas]
            exact mul_le_mul' le_rfl ((lintegral_mono_set (openCubeSet_subset_ball hx)).trans
              (lintegral_ball_dist_rpow_neg_le hR hb₀ hb₁))
      _ = B := by rw [lintegral_const, normalizedCubeMeasure_apply_univ, mul_one]
  have hB : B ^ (1 / 2 : ℝ) = ENNReal.ofReal
      (K * Real.sqrt (radialKernelConst d b) * (3 : ℝ) ^ ((m : ℝ) / 4)) := by
    have hscale : R ^ d * R ^ (-b) = R ^ (1 / 2 : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_add hR]
      congr 1
      dsimp only [b]
      ring
    have hrs : Real.sqrt (R ^ (1 / 2 : ℝ)) = (3 : ℝ) ^ ((m : ℝ) / 4) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hR.le]
      dsimp only [R]
      rw [← Real.rpow_intCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3)]
      congr 1
      ring
    dsimp only [B]
    rw [hscale, ← ENNReal.ofReal_mul (sq_nonneg K),
      ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num),
      ← Real.sqrt_eq_rpow, Real.sqrt_mul (sq_nonneg K), Real.sqrt_sq hK,
      Real.sqrt_mul hc.le, hrs, mul_assoc]
  have hbound := (ENNReal.rpow_le_rpow hbnd (by norm_num : (0 : ℝ) ≤ 1 / 2)).trans_eq hB
  have hseminorm := he.trans_le hbound
  exact ⟨memCubeEuclideanWsp_iff.mpr ⟨hfm, hseminorm.trans_lt ENNReal.ofReal_lt_top⟩,
    hseminorm⟩

end SpontaneousStochasticity.Iterate
