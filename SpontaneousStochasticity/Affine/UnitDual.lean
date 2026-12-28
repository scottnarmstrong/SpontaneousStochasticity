module

public import SpontaneousStochasticity.Affine.Endpoint
public import SpontaneousStochasticity.FractionalNecas.CubeDual
public import SpontaneousStochasticity.FractionalNecas.TestRegularity
public import Homogenization.Deterministic.WeakNormInterfaces.Definitions
import Homogenization.Deterministic.CoarsePoincareRHS.TerminalBounds
import Homogenization.Sobolev.Fractional.ContinuousInterpolation.ContinuousDiscreteKBridge
import Homogenization.Book.Ch03.Theorems.PublicInternalBridges.CoeffField

/-!
# Discrete and fractional negative norms on the unit cube

The order-one-eighth negative Besov estimate controls the normalized
fractional dual used in the Nečas inequality. The discrete seminorm
uses the Euclidean size of the block averages.
-/

public section

namespace SpontaneousStochasticity.Affine

open Homogenization Homogenization.Book Homogenization.Book.Ch03.ABK26 MeasureTheory
open SpontaneousStochasticity.FractionalNecas
open Algsuperdiff.Section4.Provider.ExcessDecay
open scoped ENNReal

variable {d : ℕ}

private theorem unit_negative_depth_le (s : FractionalOrder)
    (F : CubeEuclideanLpField (originCube d 0) FiniteLpExponent.two) (j : ℕ) :
    cubeEuclideanNegativeBesovDepthEnergy (originCube d 0) s FiniteLpExponent.two F j ≤
      ENNReal.ofReal ((cubeBesovNegativeVectorDepthSeminorm
        (originCube d 0) s.1 F.toField j) ^ 2) := by
  let Q := originCube d 0
  let D := descendantsAtDepth Q j
  let B := cubeBesovNegativeVectorDepthAverage Q F.toField j
  have hD : 0 < (D.card : ℝ) := by exact_mod_cast (descendantsAtDepth_nonempty Q j).card_pos
  have hB := cubeBesovNegativeVectorDepthAverage_nonneg Q F.toField j
  have hweight : Real.rpow 3 (-s.1 * (j : ℝ) * 2) =
      (Real.rpow 3 (-s.1 * (j : ℝ))) ^ (2 : ℕ) := by
    calc
      _ = Real.rpow (Real.rpow 3 (-s.1 * (j : ℝ))) (2 : ℝ) :=
        Real.rpow_mul (by norm_num) _ _
      _ = _ := Real.rpow_natCast _ 2
  have hscale : s.1 * (2 : ℝ) * (((Q.scale - (j : ℤ) : ℤ) : ℝ)) = -s.1 * (j : ℝ) * 2 := by
    have hz : Q.scale = 0 := rfl
    simp only [hz, zero_sub, Int.cast_neg, Int.cast_natCast]
    ring
  have hsum : (∑ R ∈ D, ‖cubeAverageVec R F.toField‖ ^ 2) ≤
      ∑ R ∈ D, vecNormSq (cubeAverageVec R F.toField) := by
    refine Finset.sum_le_sum fun R _ => ?_
    have h := (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).2
      (HilbertVec.norm_le_norm_ofVec (cubeAverageVec R F.toField))
    rw [HilbertVec.norm_sq_eq_sum_sq] at h
    simpa only [vecNormSq, vecDot, pow_two] using h
  have hDscale : descendantsAtScale Q (Q.scale - (j : ℤ)) = D := by
    rw [descendantsAtScale_eq_descendantsAtDepth Q (sub_le_self _ (Int.natCast_nonneg j))]
    simp [D]
  unfold cubeEuclideanNegativeBesovDepthEnergy cubeBesovNegativeVectorDepthSeminorm
  change ENNReal.ofReal (Real.rpow 3 (s.1 * FiniteLpExponent.two.exponent.toReal *
      (((Q.scale - (j : ℤ) : ℤ) : ℝ)))) *
      ((descendantsAtScale Q (Q.scale - (j : ℤ))).card : ℝ≥0∞)⁻¹ *
      (descendantsAtScale Q (Q.scale - (j : ℤ))).attach.sum (fun R =>
        (ENNReal.ofReal ‖cubeAverageVec R.1 F.toField‖) ^ FiniteLpExponent.two.exponent.toReal) ≤
      ENNReal.ofReal ((Real.rpow 3 (-s.1 * (j : ℝ)) * Real.sqrt B) ^ 2)
  rw [show FiniteLpExponent.two.exponent.toReal = 2 by simp, hscale, hweight, hDscale]
  simp only [ENNReal.rpow_two]
  rw [Finset.sum_attach D (fun R : TriadicCube d => (ENNReal.ofReal ‖cubeAverageVec R F.toField‖) ^ 2)]
  simp_rw [← ENNReal.ofReal_pow (norm_nonneg _) 2]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => sq_nonneg _),
    ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_inv_of_pos hD,
    ← ENNReal.ofReal_mul (sq_nonneg _), ← ENNReal.ofReal_mul
      (mul_nonneg (sq_nonneg _) (inv_nonneg.mpr hD.le)),
    mul_pow, Real.sq_sqrt hB]
  apply ENNReal.ofReal_le_ofReal
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hD.le)) (sq_nonneg _)

/-- The Euclidean running-scale seminorm on the unit cube is bounded by the
real-valued negative Besov seminorm at the same exponent. -/
theorem affine_unit_negative_besov_le (s : FractionalOrder)
    (F : CubeEuclideanLpField (originCube d 0) FiniteLpExponent.two) :
    cubeEuclideanNegativeBesovESeminorm (originCube d 0) s FiniteLpExponent.two F ≤
      ENNReal.ofReal (cubeBesovNegativeVectorSeminormTwo (originCube d 0) s.1 F.toField) := by
  let Q := originCube d 0
  let N := cubeBesovNegativeVectorSeminormTwo Q s.1 F.toField
  have hF : MemLp F.toField (2 : ℝ≥0∞) (normalizedCubeMeasure Q) := by
    let T := (HilbertVec.continuousLinearEquivVec d).toContinuousLinearMap
    simpa only [FiniteLpExponent.two_exponent, Function.comp_def, T, ContinuousLinearEquiv.coe_coe,
      HilbertVec.continuousLinearEquivVec_apply, HilbertVec.toVec_ofVec]
      using T.comp_memLp' F.euclideanMemLp
  have hB := cubeBesovNegativeVectorPartialSeminormTwo_bddAbove_of_memLp Q s.2.1 F.toField hF
  have hN := cubeBesovNegativeVectorSeminormTwo_nonneg_of_bddAbove Q s.1 F.toField hB
  have hpartial (n : ℕ) : cubeBesovNegativeVectorPartialSeminormTwo Q s.1 n F.toField ≤ N :=
    cubeBesovNegativeVectorPartialSeminormTwo_le_seminormTwo_of_bddAbove Q s.1 F.toField hB n
  have hsum : (∑' j, cubeEuclideanNegativeBesovDepthEnergy Q s FiniteLpExponent.two F j) ≤
      ENNReal.ofReal (N ^ 2) := by
    apply ENNReal.tsum_le_of_sum_range_le
    intro n
    cases n with
    | zero => simp
    | succ n =>
      calc
        _ ≤ ∑ j ∈ Finset.range (n + 1), ENNReal.ofReal
            ((cubeBesovNegativeVectorDepthSeminorm Q s.1 F.toField j) ^ 2) :=
          Finset.sum_le_sum fun j _ => unit_negative_depth_le s F j
        _ = ENNReal.ofReal ((cubeBesovNegativeVectorPartialSeminormTwo Q s.1 n F.toField)^2) := by
          rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => sq_nonneg _),
            cubeBesovNegativeVectorPartialSeminormTwo, Real.sq_sqrt (Finset.sum_nonneg
              fun _ _ => sq_nonneg _)]
        _ ≤ ENNReal.ofReal (N ^ 2) := by
          apply ENNReal.ofReal_le_ofReal
          apply (sq_le_sq₀ (Real.sqrt_nonneg _) hN).2
          exact hpartial n
  rw [cubeEuclideanNegativeBesovESeminorm_eq_tsum_depthEnergy,
    show FiniteLpExponent.two.exponent.toReal⁻¹ = (1 / 2 : ℝ) by simp]
  refine (ENNReal.rpow_le_rpow hsum (by norm_num)).trans_eq ?_
  rw [ENNReal.ofReal_pow hN, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
  norm_num [Q]

/-- The order-minus-one-eighth mean-free dual of the homogeneous gradient
difference on the unit cube is bounded by the order-one-sixteenth defect.
This is the gradient leg of ABK (2.121) at unit scale and reference value one. -/
theorem exists_unit_homogeneous_fractional_endpoint (d : ℕ) [NeZero d] :
    ∃ C : ℝ≥0∞, C < ∞ ∧ ∀ (a : Ch03.CoeffFamily d)
      (w : Ch03.CoarseGrainingComparisonDatum (originCube d 0) a
        (scalarComparator (d := d) zero_lt_one) 0),
      let Q := originCube d 0
      let A := Ch03.publicCoeffField Q a
      necasUnitMeanFreeDualENorm necasOrder (fun x => w.u.grad x - w.v.grad x) ≤
        C * ENNReal.ofReal
          (Ch02.HomogenizationErrorOnCube Q (1 / 16) .infinity (.finite 1) a (scalarMatrix 1) *
            Real.sqrt (cubeAverage Q (coefficientEnergyDensity A w.u.grad))) := by
  obtain ⟨C, hC, hestimate⟩ := exists_homogeneous_negative_besov_endpoint d
  let K := cubeEuclideanNegativeWspSmoothDualBesovConstant d
  have hK : K < ∞ := cubeEuclideanNegativeWspSmoothDualBesovConstant_lt_top d
  refine ⟨K * ENNReal.ofReal C, ENNReal.mul_lt_top hK ENNReal.ofReal_lt_top, fun a w => ?_⟩
  let Q := originCube d 0
  let D := fun x => w.u.grad x - w.v.grad x
  have hD : MemVectorL2 (Ch02.cubeDomain Q) D :=
    w.u.grad_memVectorL2.sub w.v.grad_memVectorL2
  have hDnorm : MemLp (fun x => HilbertVec.ofVec (D x)) 2 (normalizedCubeMeasure Q) := by
    rw [normalizedCubeMeasure_originCube_zero_eq_volumeMeasureOn_openCubeSet, ← Ch02.cubeDomain_coe]
    simpa only [Function.comp_def, HilbertVec.ofVecL_apply] using
      (HilbertVec.ofVecL d).comp_memLp' hD
  let F : CubeEuclideanLpField Q FiniteLpExponent.two := ⟨D, hDnorm⟩
  have h := hestimate Q a w
  dsimp only at h
  rw [Ch03.homogenizationErrorOnCube_publicCoeffField_infinity_one_eq_ch02 a Q _ _] at h
  have hdual := (necas_unit_meanFree_le_full necasOrder D).trans
    (necas_unit_full_le_power_dual necasOrder F)
  refine hdual.trans ((cubeEuclideanNegativeWspSmoothDualENorm_le_cubeEuclideanNegativeBesovESeminorm
    d Q necasOrder FiniteLpExponent.two F).trans ?_)
  refine (mul_le_mul_right (affine_unit_negative_besov_le necasOrder F) K).trans ?_
  rw [mul_assoc C] at h
  have hreal := ENNReal.ofReal_le_ofReal h
  rw [mul_assoc, ← ENNReal.ofReal_mul hC.le]
  exact mul_le_mul_right hreal K

end SpontaneousStochasticity.Affine
