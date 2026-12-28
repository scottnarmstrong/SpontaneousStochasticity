module

public import SpontaneousStochasticity.Radial.Negative
public import SpontaneousStochasticity.Radial.MollifierTests
import SpontaneousStochasticity.Radial.TestScale
import SpontaneousStochasticity.BlockDuality.OpenCube
import Homogenization.Sobolev.PotentialSolenoidalL2

/-! # The coordinate flux estimate tested by the radial kernel -/

public section

namespace SpontaneousStochasticity.Radial

open Homogenization Homogenization.Book.Ch03.ABK26 MeasureTheory FractionalNecas
open scoped ENNReal

private theorem radial_smooth_memVectorL2 {d : ℕ} (k : ℤ)
    (g : CubeEuclideanWspSmoothTest (originCube d k) necasOrder FiniteLpExponent.two) :
    MemVectorL2 (openCubeSet (originCube d k)) g.toField := by
  have hL : MemLp (fun x => HilbertVec.ofVec (g.toField x)) 2 (normalizedCubeMeasure (originCube d k)) := by
    simpa only [FiniteLpExponent.two_exponent, CubeEuclideanWspSmoothTest.toCubeEuclideanWspField_toField]
      using g.toCubeEuclideanWspField.euclideanMemLp
  have hU := (BlockDuality.block_memLp_normalized_origin_iff k g.toField).1 hL
  rw [BlockDuality.block_openCube_origin] at hU
  let E := (HilbertVec.continuousLinearEquivVec d).toContinuousLinearMap
  exact E.comp_memLp' hU

private theorem radial_integrable_pair {d : ℕ} (k : ℤ) {f g : Vec d → Vec d}
    (hf : MemVectorL2 (openCubeSet (originCube d k)) f)
    (hg : MemVectorL2 (openCubeSet (originCube d k)) g) :
    Integrable (fun x => vecDot (f x) (g x)) (normalizedCubeMeasure (originCube d k)) := by
  rw [normalizedCubeMeasure, cubeMeasure, volume_restrict_cubeSet_eq_volume_restrict_openCubeSet]
  exact (integrableOn_vecDot_of_memVectorL2 hf hg).smul_measure ENNReal.ofReal_ne_top

private theorem radial_flux_test_scale (k : ℤ) :
    (ENNReal.ofReal ((3 : ℝ) ^ k)) ^ (-(1 / 8 : ℝ)) =
      ENNReal.ofReal (Real.rpow 3 (-(1 / 8 : ℝ) * (k : ℝ))) := by
  rw [ENNReal.ofReal_rpow_of_pos (by positivity : 0 < (3 : ℝ) ^ k)]
  change ENNReal.ofReal (((3 : ℝ) ^ k) ^ (-(1 / 8 : ℝ))) =
    ENNReal.ofReal ((3 : ℝ) ^ (-(1 / 8 : ℝ) * (k : ℝ)))
  rw [← Real.rpow_intCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3), mul_comm (k : ℝ) (-(1 / 8 : ℝ))]

/-- The normalized pairings giving the flux conclusion, one coordinate at a
time. On the cube of side (3^{m+1}) the test is \\(|Q|\\zeta_m\\). -/
theorem exists_radial_flux_coordinates_centered (d : ℕ) (hd : 2 ≤ d) (ζ : Vec d → ℝ)
    (hζ : ContDiff ℝ (⊤ : ℕ∞) ζ) :
    letI : NeZero d := ⟨by omega⟩
    ∃ C : ℝ≥0∞, C < ∞ ∧
      ∀ (k : ℤ) (a : Book.Ch02.CoeffOn (Book.Ch02.cubeDomain (originCube d k)))
        (ν σ : ℝ), 0 < ν → 0 < σ →
        (∀ᵐ x ∂normalizedCubeMeasure (originCube d k), symmPart (a.toCoeffField x) = scalarMatrix ν) →
        ∀ (g : Vec d → Vec d),
        MemCubeEuclideanFullWsp (originCube d k) ⟨3 / 8, by norm_num, by norm_num⟩ FiniteLpExponent.two g →
        ∀ w v : H1Function (openCubeSet (originCube d k)),
        IsForcedEquation (originCube d k) a w g →
        IsScalarForcedEquation (originCube d k) σ v g →
        HasH10Difference (originCube d k) w v →
        ∀ i : Fin d, (ENNReal.ofReal σ)⁻¹ * ENNReal.ofReal |∫ x,
          ((3 : ℝ) ^ d * ζ ((3 : ℝ) • (((3 : ℝ) ^ k)⁻¹ • x))) *
            matVecMul (a.toCoeffField x - scalarMatrix σ) (w.grad x) i
                ∂normalizedCubeMeasure (originCube d k)| ≤
          C * radialComparisonBudget k a ν σ w g := by
  let : NeZero d := ⟨by omega⟩
  obtain ⟨A, hA, hneg⟩ := exists_radial_negative_centered d hd
  obtain ⟨B, hB, hBtest⟩ := exists_radial_kernel_test_bound d ζ hζ
  refine ⟨ENNReal.ofReal B * A, ENNReal.mul_lt_top ENNReal.ofReal_lt_top hA, ?_⟩
  intro k a ν σ hν hσ hsym g hg w v hw hv htrace i
  let Q := originCube d k
  let r := (3 : ℝ) ^ k
  have hr : 0 < r := by dsimp [r]; positivity
  let μ := normalizedCubeMeasure Q
  let F := fun x => matVecMul (a.toCoeffField x) (w.grad x) - σ • v.grad x
  let D := fun x => w.grad x - v.grad x
  let T : Vec d → Vec d := fun x => ((3 : ℝ) ^ d * ζ ((3 : ℝ) • x)) • basisVec i
  let c : Vec d := fun j => ∫ y, T y j ∂normalizedCubeMeasure (originCube d 0)
  let ψ : Vec d → Vec d := fun x => T (r⁻¹ • x)
  let t := Real.rpow r (-(1 / 8 : ℝ)) * B
  have ht : 0 < t := mul_pos (Real.rpow_pos_of_pos hr _) hB
  have hT : ContDiff ℝ (⊤ : ℕ∞) T := by
    have hs : ContDiff ℝ (⊤ : ℕ∞) (fun x : Vec d => (3 : ℝ) • x) := by fun_prop
    exact (contDiff_const.mul (hζ.comp hs)).smul contDiff_const
  have hψ : ContDiff ℝ (⊤ : ℕ∞) ψ := by
    apply hT.comp
    fun_prop
  let G : CubeEuclideanWspSmoothTest (originCube d 0) necasOrder FiniteLpExponent.two := ⟨ψ, hψ⟩
  let G₀ : CubeEuclideanWspSmoothTest (originCube d 0) necasOrder FiniteLpExponent.two :=
    ⟨fun x => ψ x - c, hψ.sub contDiff_const⟩
  obtain ⟨hψn, hψ₀n, hmean⟩ := radial_dilated_test_norms T r hr
  have hTin (j : Fin d) : Integrable (fun x => T x j) (normalizedCubeMeasure (originCube d 0)) := by
    let T' : CubeEuclideanWspSmoothTest (originCube d 0) necasOrder FiniteLpExponent.two := ⟨T, hT⟩
    have h := T'.toCubeEuclideanWspField.euclideanMemLp
    rw [CubeEuclideanWspSmoothTest.toCubeEuclideanWspField_toField, FiniteLpExponent.two_exponent,
      memLp_piLp_iff] at h
    exact (h j).integrable (by norm_num)
  have ht_eq : ENNReal.ofReal t = (ENNReal.ofReal r) ^ (-(1 / 8 : ℝ)) * ENNReal.ofReal B := by
    rw [show t = r ^ (-(1 / 8 : ℝ)) * B from rfl, ENNReal.ofReal_mul (Real.rpow_nonneg hr.le _),
      ENNReal.ofReal_rpow_of_pos hr]
  have hFG := radial_full_pair_le 0 hr necasOrder F G ht (by
    change necasCubeTestENorm necasOrder 0 r ψ ≤ ENNReal.ofReal t
    rw [hψn, ht_eq]
    exact mul_le_mul_right (hBtest i).1 _)
  have hDG := radial_meanFree_pair_le 0 hr necasOrder D G₀ ht (by
    change necasCubeTestENorm necasOrder 0 r (fun x => ψ x - c) ≤ ENNReal.ofReal t
    rw [hψ₀n, ht_eq]
    exact mul_le_mul_right (hBtest i).2 _) (hmean hTin)
  change ENNReal.ofReal |∫ x, vecDot (F x) (ψ x) ∂necasCubeMeasure 0 r| ≤ _ at hFG
  change ENNReal.ofReal |∫ x, vecDot (D x) (ψ x - c) ∂necasCubeMeasure 0 r| ≤ _ at hDG
  rw [← radial_normalized_origin_eq] at hFG hDG
  have hψL := radial_smooth_memVectorL2 k (⟨ψ, hψ⟩ : CubeEuclideanWspSmoothTest Q necasOrder FiniteLpExponent.two)
  change MemVectorL2 (openCubeSet Q) ψ at hψL
  rw [radial_centered_gradient_pair_sub_const k htrace hψL c] at hDG
  have hsplit : (∫ x, vecDot (matVecMul (a.toCoeffField x - scalarMatrix σ) (w.grad x)) (ψ x) ∂μ) =
      (∫ x, vecDot (F x) (ψ x) ∂μ) - σ * (∫ x, vecDot (D x) (ψ x) ∂μ) := by
    have hF : MemVectorL2 (openCubeSet Q) F :=
      (memVectorL2_matVecMul_pointwiseCoeffOn_flux Q a w).sub (v.grad_memVectorL2.const_smul σ)
    have hD : MemVectorL2 (openCubeSet Q) D := w.grad_memVectorL2.sub v.grad_memVectorL2
    have he (x : Vec d) : matVecMul (a.toCoeffField x - scalarMatrix σ) (w.grad x) = F x - σ • D x := by
      simp only [F, D, sub_matVecMul, matVecMul_scalarMatrix, smul_sub, sub_sub_sub_cancel_right]
    simp_rw [he, sub_eq_add_neg, vecDot_add_left, vecDot_neg_left, vecDot_smul_left]
    simp only [← sub_eq_add_neg]
    rw [integral_sub (radial_integrable_pair k hF hψL)
        (radial_integrable_pair k hD hψL |>.const_mul σ), integral_const_mul]
  have hc : ENNReal.ofReal |∫ x, vecDot (matVecMul (a.toCoeffField x - scalarMatrix σ) (w.grad x)) (ψ x) ∂μ| ≤
      (ENNReal.ofReal σ * necasCubeMeanFreeDualENorm necasOrder 0 r D +
        necasCubeFullDualENorm necasOrder 0 r F) * ENNReal.ofReal t := by
    rw [hsplit]
    refine (ENNReal.ofReal_le_ofReal (abs_sub _ _)).trans ?_
    rw [abs_mul, abs_of_pos hσ, ENNReal.ofReal_add (abs_nonneg _) (mul_nonneg hσ.le (abs_nonneg _)),
      ENNReal.ofReal_mul hσ.le, add_comm, add_mul, mul_assoc]
    exact add_le_add (mul_le_mul_right hDG _) hFG
  have hn := hneg k a ν σ hν hσ hsym g hg w v hw hv htrace
  change (ENNReal.ofReal σ)⁻¹ * _ ≤ _
  simp only [ψ, T, vecDot_smul_right, vecDot_basisVec_right] at hc
  refine (mul_le_mul_right hc _).trans ?_
  rw [ht_eq, radial_flux_test_scale k]
  convert mul_le_mul_right hn (ENNReal.ofReal B) using 1 <;> ac_rfl

end SpontaneousStochasticity.Radial
