module

public import SpontaneousStochasticity.Radial.Laplace
public import SpontaneousStochasticity.Radial.LaplaceEnergy
public import SpontaneousStochasticity.Radial.FractionalPoincare
import SpontaneousStochasticity.BlockDuality.OpenCube
import Homogenization.Book.Ch03.Theorems.PublicInternalBridges.H1Transport

/-! # The fractional load controls the forced correction to the harmonic replacement -/

public section

namespace SpontaneousStochasticity.Radial

open Homogenization Homogenization.Book.Ch03.ABK26 MeasureTheory
open Algsuperdiff.Section4.Support Algsuperdiff.Section4.Provider.ExcessDecay
open scoped ENNReal

private theorem radial_forced_sub_harmonic {d : ℕ} (Q : TriadicCube d) (σ : ℝ)
    (w v h : H1Function (openCubeSet Q)) (g : Vec d → Vec d)
    (hv : IsScalarForcedEquation Q σ v g) (hh : IsWeaklyHarmonicOn (openCubeSet Q) h)
    (htraceV : HasH10Difference Q w v) (htraceH : HasH10Difference Q w h) :
    ∃ η : H10Function (openCubeSet Q),
      η.toH1Function.toFun =ᵐ[volumeMeasureOn (openCubeSet Q)] (fun x => v.toFun x - h.toFun x) ∧
      IsDivFormWeakSolutionOn (fun _ => scalarMatrix σ) (openCubeSet Q) η.toH1Function g := by
  obtain ⟨ηv, hηv⟩ := htraceV
  obtain ⟨ηh, hηh⟩ := htraceH
  let η := ηh - ηv
  have hη : η.toH1Function.toFun =ᵐ[volumeMeasureOn (openCubeSet Q)] (v - h).toFun := by
    change (ηh.toH1Function - ηv.toH1Function).toFun =ᵐ[_] (v - h).toFun
    filter_upwards [hηh, hηv] with x hx hy
    simp only [H1Function.sub_toFun]
    rw [hx, hy]
    ring
  refine ⟨η, by simpa only [H1Function.sub_toFun] using hη, ?_⟩
  have hgrad := Book.Ch03.H1Function.grad_ae_eq_of_toFun_ae_eq (isOpen_openCubeSet Q) hη
  intro φ
  have hV : MemVectorL2 (openCubeSet Q) (fun x => σ • v.grad x) := v.grad_memVectorL2.const_smul σ
  have hH : MemVectorL2 (openCubeSet Q) (fun x => σ • h.grad x) := h.grad_memVectorL2.const_smul σ
  change (∫ x in openCubeSet Q, vecDot (matVecMul (scalarMatrix σ) (η.toH1Function.grad x)) (φ.toH1Function.grad x)) = _
  simp_rw [matVecMul_scalarMatrix]
  calc
    _ = ∫ x in openCubeSet Q, vecDot (σ • v.grad x - σ • h.grad x) (φ.toH1Function.grad x) := by
      apply integral_congr_ae
      filter_upwards [hgrad] with x hx
      rw [hx, H1Function.sub_grad, smul_sub]
    _ = _ := by
      rw [integral_vecDot_sub_left_split hV hH (fun _ => rfl) φ]
      have hforce := hv φ
      simp_rw [matVecMul_scalarMatrix] at hforce
      rw [hforce]
      simp_rw [vecDot_smul_left]
      rw [integral_const_mul, hh φ, mul_zero, sub_zero]

/-- The order-(3/8) centered load estimate for the Laplace correction,
with the inverse side length on the left as in §5.2. -/
theorem exists_radial_harmonic_correction (d : ℕ) [NeZero d] :
    ∃ C : ℝ≥0∞, C < ∞ ∧ ∀ (k : ℤ) {σ : ℝ}, 0 < σ →
      let Q := originCube d k
      ∀ (w v h : H1Function (openCubeSet Q)) (g : Vec d → Vec d),
      MemCubeEuclideanFullWsp Q ⟨3 / 8, by norm_num, by norm_num⟩ FiniteLpExponent.two g →
      IsScalarForcedEquation Q σ v g → IsWeaklyHarmonicOn (openCubeSet Q) h →
      HasH10Difference Q w v → HasH10Difference Q w h →
      (ENNReal.ofReal ((3 : ℝ) ^ k))⁻¹ *
          eLpNorm (fun x => v.toFun x - h.toFun x) 2 (normalizedCubeMeasure Q) ≤
        C * (ENNReal.ofReal σ)⁻¹ * ENNReal.ofReal (Real.rpow 3 (3 / 8 * (k : ℝ))) *
          cubeEuclideanWspESeminorm Q ⟨3 / 8, by norm_num, by norm_num⟩ FiniteLpExponent.two g := by
  obtain ⟨P, hP, hpoinc⟩ := exists_radial_zero_trace_poincare d
  let D := (cubeEuclideanWspMetricComparisonConstant d FiniteLpExponent.two) ^ (1 / 2 : ℝ)
  have hD : D < ∞ := ENNReal.rpow_lt_top_of_nonneg (by norm_num)
    (cubeEuclideanWspMetricComparisonConstant_lt_top d FiniteLpExponent.two).ne
  refine ⟨P * D, ENNReal.mul_lt_top hP hD, ?_⟩
  intro k σ hσ Q w v h g hg hv hh htraceV htraceH
  let r := (3 : ℝ) ^ k
  have hr : 0 < r := by dsimp [r]; positivity
  let μ := normalizedCubeMeasure Q
  let c : Vec d := HilbertVec.continuousLinearEquivVec d (∫ x, HilbertVec.ofVec (g x) ∂μ)
  have hg₂ : MemLp (fun x => HilbertVec.ofVec (g x)) 2 μ := by
    simpa only [FiniteLpExponent.two_exponent] using hg.1
  have hgraw : MemVectorL2 (openCubeSet Q) g := by
    have h := (BlockDuality.block_memLp_normalized_origin_iff k g).1 hg₂
    rw [BlockDuality.block_openCube_origin] at h
    exact (HilbertVec.continuousLinearEquivVec d).toContinuousLinearMap.comp_memLp' h
  have hvol : IsFiniteMeasure (volumeMeasureOn (openCubeSet Q)) :=
    (isOpenBoundedConvexDomain_openCubeSet Q).isFiniteMeasure_restrict_volume
  obtain ⟨η, hη, hηeq⟩ := radial_forced_sub_harmonic Q σ w v h g hv hh htraceV htraceH
  have hp := hpoinc 0 k (η.castDomain (BlockDuality.block_openCube_origin k).symm)
  rw [H10Function.castDomain_toH1Function_toFun, H10Function.castDomain_toH1Function_grad] at hp
  rw [congrArg volumeMeasureOn (BlockDuality.block_openCube_origin (d := d) k)] at hp
  have he := radial_laplace_zero_trace_gradient_le hσ η hgraw hηeq c
  have hhL := hp.trans (mul_le_mul_right he _)
  have hnorm : μ = ENNReal.ofReal (cubeVolume Q)⁻¹ • volumeMeasureOn (openCubeSet Q) := by
    rw [show μ = normalizedCubeMeasure Q from rfl, normalizedCubeMeasure, cubeMeasure,
      volume_restrict_cubeSet_eq_volume_restrict_openCubeSet]
  have hl (f : Vec d → ℝ) :
      eLpNorm f 2 μ = (ENNReal.ofReal (cubeVolume Q)⁻¹) ^ (1 / 2 : ℝ) *
        eLpNorm f 2 (volumeMeasureOn (openCubeSet Q)) := by
    rw [hnorm, eLpNorm_smul_measure_of_ne_zero_of_ne_top (by norm_num) (by norm_num)]
    norm_num [smul_eq_mul, ENNReal.toReal_div, ENNReal.toReal_ofNat]
  have hlv (f : Vec d → HilbertVec d) :
      eLpNorm f 2 μ = (ENNReal.ofReal (cubeVolume Q)⁻¹) ^ (1 / 2 : ℝ) *
        eLpNorm f 2 (volumeMeasureOn (openCubeSet Q)) := by
    rw [hnorm, eLpNorm_smul_measure_of_ne_zero_of_ne_top (by norm_num) (by norm_num)]
    norm_num [smul_eq_mul, ENNReal.toReal_div, ENNReal.toReal_ofNat]
  have hη' : η.toH1Function.toFun =ᵐ[μ] fun x => v.toFun x - h.toFun x := by
    rw [hnorm]
    exact Measure.ae_smul_measure hη (ENNReal.ofReal (cubeVolume Q)⁻¹)
  have hcent (x : Vec d) : HilbertVec.ofVec (g x - c) = (HilbertVec.ofVec (g x)) -
      ∫ y, HilbertVec.ofVec (g y) ∂μ := by
    simp only [← HilbertVec.continuousLinearEquivVec_symm_apply, map_sub, c,
      ContinuousLinearEquiv.symm_apply_apply]
  have hload := radial_fractional_poincare_centered k ⟨3 / 8, by norm_num, by norm_num⟩ hg₂
  have hnormBound : (ENNReal.ofReal r)⁻¹ * eLpNorm (fun x => v.toFun x - h.toFun x) 2 μ ≤
      P * (ENNReal.ofReal σ)⁻¹ * eLpNorm (fun x => HilbertVec.ofVec (g x - c)) 2 μ := by
    rw [← eLpNorm_congr_ae hη', hl, hlv]
    refine (mul_le_mul_right (mul_le_mul_right hhL _) _).trans_eq ?_
    rw [show ENNReal.ofReal ((3 : ℝ) ^ k) = ENNReal.ofReal r from rfl]
    have hcancel := ENNReal.inv_mul_cancel (ENNReal.ofReal_ne_zero_iff.mpr hr) ENNReal.ofReal_ne_top
    calc
      _ = ((ENNReal.ofReal r)⁻¹ * ENNReal.ofReal r) *
          (P * (ENNReal.ofReal σ)⁻¹ * ((ENNReal.ofReal (cubeVolume Q)⁻¹) ^ (1 / 2 : ℝ) *
            eLpNorm (fun x => HilbertVec.ofVec (g x - c)) 2 (volumeMeasureOn (openCubeSet Q)))) := by ac_rfl
      _ = _ := by rw [hcancel, one_mul]
  refine hnormBound.trans ?_
  simp_rw [hcent]
  refine (mul_le_mul_right hload _).trans_eq ?_
  change P * (ENNReal.ofReal σ)⁻¹ * (D * ENNReal.ofReal (Real.rpow r (3 / 8)) * _) = _
  rw [show Real.rpow r (3 / 8) = Real.rpow 3 (3 / 8 * (k : ℝ)) by
    change (((3 : ℝ) ^ k) ^ (3 / 8 : ℝ)) = (3 : ℝ) ^ (3 / 8 * (k : ℝ))
    rw [← Real.rpow_intCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3), mul_comm (k : ℝ)]]
  ac_rfl

end SpontaneousStochasticity.Radial
