module

public import SpontaneousStochasticity.Radial.CoarseGraining
public import SpontaneousStochasticity.Radial.DualNorm
public import SpontaneousStochasticity.FractionalNecas.TestRegularity
import Homogenization.Sobolev.Fractional.ExactOverlapEuclideanLpComparison

/-! # ABK Proposition 2.21 at the forced radial comparison orders -/

public section

namespace SpontaneousStochasticity.Radial

open Homogenization Homogenization.Book.Ch03 Homogenization.Book.Ch03.ABK26 FractionalNecas
open scoped ENNReal

/-- ABK (2.119) for p = 2 and a cutoff one level below the parent, with
mean-free gradient tests, full flux tests and a Gagliardo forcing seminorm. -/
theorem exists_radial_ABK_prop221 (d : ℕ) (hd : 2 ≤ d) :
    letI : NeZero d := ⟨by omega⟩
    let s₁ : FractionalOrder := ⟨1 / 16, by norm_num, by norm_num⟩
    let s₂ : FractionalOrder := ⟨3 / 8, by norm_num, by norm_num⟩
    ∃ C : ℝ≥0∞, C < ∞ ∧
      ∀ (k : ℤ) (a : Book.Ch02.CoeffOn (Book.Ch02.cubeDomain (originCube d k)))
        (σ : ℝ) (hσ : 0 < σ) (g : Vec d → Vec d),
        MemCubeEuclideanFullWsp (originCube d k) s₂ FiniteLpExponent.two g →
        ∀ w v : H1Function (openCubeSet (originCube d k)),
        IsForcedEquation (originCube d k) a w g →
        IsScalarForcedEquation (originCube d k) σ v g →
        HasH10Difference (originCube d k) w v →
        let Q := originCube d k
        let n := k - 1
        let hn : n ≤ Q.scale := by change k - 1 ≤ k; omega
        let r := (3 : ℝ) ^ k
        let p := FiniteLpExponent.two
        let s := necasOrder
        ENNReal.ofReal ((3 : ℝ) ^ (-s.1 * (k : ℝ))) *
            (ENNReal.ofReal σ * necasCubeMeanFreeDualENorm s 0 r
              (fun x => w.grad x - v.grad x) +
              necasCubeFullDualENorm s 0 r
                (fun x => matVecMul (a.toCoeffField x) (w.grad x) - σ • v.grad x)) ≤
          C * (ENNReal.ofReal s.1)⁻¹ * (ENNReal.ofReal σ) ^ (1 / 2 : ℝ) *
              Book.Ch02.parentTruncatedHomogenizationErrorInfinityOneScalar Q n hn a σ hσ s₁ *
              weightedLocalSymmetricEnergyLp Q n hn a w s₁ s p +
            C * (ENNReal.ofReal s.1) ^ (-(9 / 2 : ℝ)) *
              (ENNReal.ofReal (s₂.1 - s.1))⁻¹ *
              (1 + (Book.Ch02.parentTruncatedHomogenizationErrorInfinityTwoScalar
                Q n hn a σ hσ (fractionalOrderHalf s₁)) ^ 2) *
              ENNReal.ofReal (Real.rpow 3 (s₂.1 * (n : ℝ))) *
              cubeEuclideanWspESeminorm Q s₂ p g := by
  let : NeZero d := ⟨by omega⟩
  let p := FiniteLpExponent.two
  let D := (cubeEuclideanOverlapToWspPowerConstant d p) ^ (p.exponent.toReal)⁻¹
  have hD : D < ∞ := ENNReal.rpow_lt_top_of_nonneg
    (inv_nonneg.mpr ENNReal.toReal_nonneg) (cubeEuclideanOverlapToWspPowerConstant_lt_top d p).ne
  obtain ⟨C, hC, hbound⟩ := exists_radial_coarseGraining_smoothDual d hd
  let C' := C * (1 + D)
  have hC' : C' < ∞ := ENNReal.mul_lt_top hC (ENNReal.add_lt_top.mpr ⟨ENNReal.one_lt_top, hD⟩)
  have hCD : C * D ≤ C' := mul_le_mul_right (le_add_left (le_refl D)) C
  have hCC' : C ≤ C' := by
    simpa only [mul_one] using mul_le_mul_right (le_add_right (le_refl (1 : ℝ≥0∞))) C
  refine ⟨C', hC', ?_⟩
  intro k a σ hσ g hg w v hw hv htrace
  let Q := originCube d k
  let G : CubeEuclideanLpField Q p := ⟨g, hg.1⟩
  let s₂ : FractionalOrder := ⟨3 / 8, by norm_num, by norm_num⟩
  have hgBound : ABK26.cubeEuclideanPositiveBesovOverlapESeminorm Q s₂ p g ≤
      D * cubeEuclideanWspESeminorm Q s₂ p g :=
    cubeEuclideanOverlap_le_rootConstant_mul_wsp Q s₂ p G
  have hgrad := (necas_cube_meanFree_le_full necasOrder 0 ((3 : ℝ) ^ k)
    (centeredCubeGradientDifferenceL2Field k w v).toField).trans
      (radial_centered_full_dual_le_smoothDual k necasOrder
        (centeredCubeGradientDifferenceL2Field k w v))
  have hflux := radial_centered_full_dual_le_smoothDual k necasOrder
    (centeredCubeFluxDifferenceL2Field k a σ w v)
  have hcompare := hbound k a σ hσ g hg w v hw hv htrace
  rw [← show necasOrder = ⟨1 / 8, by norm_num, by norm_num⟩ from rfl] at hcompare
  refine (le_trans ?_ hcompare).trans ?_
  · rw [centeredCubeFluxComparisonSmoothDualLHS]
    exact mul_le_mul_right (add_le_add (mul_le_mul_right hgrad _) hflux) _
  · unfold localCoarseGrainingLpRHS
    refine add_le_add ?_ ?_
    · gcongr
    · refine (mul_le_mul_right hgBound _).trans ?_
      simp only [mul_assoc]
      rw [mul_left_comm _ D, mul_left_comm _ D, mul_left_comm _ D, mul_left_comm _ D,
        ← mul_assoc C D]
      gcongr

end SpontaneousStochasticity.Radial
