module

public import Homogenization.Sobolev.Fractional.EuclideanWsp
public import Homogenization.Deterministic.ConstantCoefficientDirichletBesov.CubeVectorH1
import Homogenization.Deterministic.ConstantCoefficientDirichletBesov.OverlapPoincare
import Homogenization.Sobolev.Fractional.ExactOverlapEuclideanLpComparison
import Homogenization.Sobolev.Fractional.ContinuousInterpolation.OverlapCoordinateBridge
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Fractional test regularity on the unit cube

The overlapping-cube Poincaré estimate bounds each depth by the H¹ gradient
size. The Euclidean fractional seminorm is controlled by the resulting
summable overlap series.
-/

public section

namespace SpontaneousStochasticity.FractionalNecas

open Homogenization MeasureTheory
open scoped ENNReal

noncomputable section

/-- The order used in the fixed-cutoff and radial comparisons. -/
@[expose] def necasOrder : FractionalOrder := ⟨1 / 8, by norm_num, by norm_num⟩

private theorem overlap_euclidean_lp_le {d : ℕ} (S : TriadicCube d)
    {g : Vec d → Vec d} (hg : MemLp g 2 (normalizedOverlapCubeMeasure S)) :
    eLpNorm (fun x => HilbertVec.ofVec (g x)) 2 (normalizedOverlapCubeMeasure S) ≤
      (d : ℝ≥0∞) * ENNReal.ofReal (overlapCubeLpNorm S 2 g) := by
  have hn := hg.eLpNorm_lt_top.ne
  change _ ≤ (d : ℝ≥0∞) * ENNReal.ofReal
    (eLpNorm g 2 (normalizedOverlapCubeMeasure S)).toReal
  rw [ENNReal.ofReal_toReal hn]
  have h := eLpNorm_mono_ae (p := (2 : ℝ≥0∞))
    (f := fun x => HilbertVec.ofVec (g x)) (g := fun x => (d : ℝ) • g x)
    ((HilbertVec.ofVecL d).continuous.comp_aestronglyMeasurable hg.aestronglyMeasurable)
    (Filter.Eventually.of_forall fun x => by
      rw [norm_smul, Real.norm_natCast]
      exact HilbertVec.norm_ofVec_le_mul_norm (g x))
  change _ ≤ eLpNorm ((d : ℝ) • g) 2 (normalizedOverlapCubeMeasure S) at h
  rw [eLpNorm_const_smul, ← ofReal_norm, Real.norm_natCast, ENNReal.ofReal_natCast] at h
  exact h

private theorem overlap_euclidean_depth_le {d : ℕ} (Q : TriadicCube d) (j : ℕ)
    (G : CubeVectorH1Function Q) :
    ((ScalarOverlap.centersAtDepth Q j).card : ℝ≥0∞)⁻¹ *
        (ScalarOverlap.centersAtDepth Q j).attach.sum (fun S =>
          (eLpNorm (fun x => HilbertVec.ofVec
            (G.toField x - ScalarOverlap.cubeAverageVec S.1 G.toField))
            2 (ScalarOverlap.normalizedCubeMeasure S.1)) ^ (2 : ℝ)) ≤
      (d : ℝ≥0∞) ^ 2 *
        ENNReal.ofReal (cubeBesovOverlappingPositiveVectorDepthAverage Q G.toField j) := by
  classical
  rw [ScalarOverlap.centersAtDepth_eq_overlapCentersAtDepth]
  let term (S : TriadicCube d) := (eLpNorm (fun x => HilbertVec.ofVec
    (G.toField x - ScalarOverlap.cubeAverageVec S G.toField))
    2 (ScalarOverlap.normalizedCubeMeasure S)) ^ (2 : ℝ)
  change _ * ((overlapCentersAtDepth Q j).attach.sum fun S => term S.val) ≤ _
  rw [Finset.sum_attach]
  dsimp only [term]
  simp only [ScalarOverlap.cubeAverageVec_eq_overlapCubeAverageVec,
    ScalarOverlap.normalizedCubeMeasure_eq_normalizedOverlapCubeMeasure, ENNReal.rpow_two]
  unfold cubeBesovOverlappingPositiveVectorDepthAverage overlapCentersAverage
  rw [ENNReal.ofReal_mul (inv_nonneg.mpr (Nat.cast_nonneg _)),
    ENNReal.ofReal_inv_of_pos (Nat.cast_pos.mpr
      (Finset.card_pos.mpr (overlapCentersAtDepth_nonempty Q j))),
    ENNReal.ofReal_natCast, ENNReal.ofReal_sum_of_nonneg (fun _ _ => sq_nonneg _)]
  rw [mul_left_comm]
  apply mul_le_mul_right
  show _ ≤ _
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro S hS
  have hg := memLp_normalizedOverlapCubeMeasure_of_memLp_normalizedCubeMeasure hS
    G.memLp_toField_normalizedCubeMeasure
  have hlocal : MemLp (overlapCubeFluctuationVec S G.toField) 2
      (normalizedOverlapCubeMeasure S) := hg.sub (memLp_const _)
  have h := pow_le_pow_left' (overlap_euclidean_lp_le S hlocal) 2
  rw [mul_pow, ← ENNReal.ofReal_pow (overlapCubeLpNorm_nonneg S 2 _)] at h
  exact h

private theorem scale_weight_term (j : ℕ) (A : ℝ) :
    ENNReal.ofReal (Real.rpow 3 ((j : ℝ) / 4)) *
      ENNReal.ofReal ((A * Real.rpow 3 (-(j : ℝ))) ^ 2) =
      ENNReal.ofReal (A ^ 2) *
        (ENNReal.ofReal (Real.rpow 3 (-(7 / 4 : ℝ)))) ^ j := by
  rw [← ENNReal.ofReal_pow (p := Real.rpow 3 (-(7 / 4 : ℝ)))
    (Real.rpow_nonneg (by norm_num) _) j,
    ← ENNReal.ofReal_mul (p := Real.rpow 3 ((j : ℝ) / 4))
      (Real.rpow_nonneg (by norm_num) _),
    ← ENNReal.ofReal_mul (sq_nonneg _)]
  have hh : Real.rpow 3 ((j : ℝ) / 4) * Real.rpow 3 (-(j : ℝ)) ^ 2 =
      Real.rpow 3 (-(7 / 4 : ℝ)) ^ j := by
    simp only [Real.rpow_eq_pow]
    rw [← Real.rpow_mul_natCast (by norm_num : 0 ≤ (3 : ℝ)),
      ← Real.rpow_add (by norm_num : 0 < (3 : ℝ)),
      ← Real.rpow_mul_natCast (by norm_num : 0 ≤ (3 : ℝ))]
    congr 1
    push_cast
    ring
  congr 1
  rw [mul_pow, mul_left_comm, hh]

private theorem overlap_energy_le {d : ℕ} (G : CubeVectorH1Function (originCube d 0)) :
    cubeEuclideanPositiveBesovOverlapPowerEnergy (originCube d 0)
      necasOrder FiniteLpExponent.two G.toField ≤
      (d : ℝ≥0∞) ^ 2 *
        ENNReal.ofReal ((cubeVectorH1OverlapPoincareConstant d *
          G.relativeGradientCoordL2NormSum) ^ 2) *
        (1 - ENNReal.ofReal (Real.rpow 3 (-(7 / 4 : ℝ))))⁻¹ := by
  let A := cubeVectorH1OverlapPoincareConstant d * G.relativeGradientCoordL2NormSum
  rw [cubeEuclideanPositiveBesovOverlapPowerEnergy, ← ENNReal.tsum_geometric,
    ← ENNReal.tsum_mul_left]
  apply ENNReal.tsum_le_tsum
  intro j
  simp only [FiniteLpExponent.two_exponent, ENNReal.toReal_ofNat, originCube,
    zero_sub, Int.cast_neg, Int.cast_natCast, necasOrder]
  have he : -(1 / 8 * 2 * -(j : ℝ)) = (j : ℝ) / 4 := by ring
  rw [he, mul_assoc]
  calc
    _ ≤ ENNReal.ofReal (Real.rpow 3 ((j : ℝ) / 4)) *
        ((d : ℝ≥0∞) ^ 2 * ENNReal.ofReal (cubeBesovOverlappingPositiveVectorDepthAverage
          (originCube d 0) G.toField j)) :=
      mul_le_mul_right (overlap_euclidean_depth_le _ j G) _
    _ ≤ ENNReal.ofReal (Real.rpow 3 ((j : ℝ) / 4)) *
        ((d : ℝ≥0∞) ^ 2 * ENNReal.ofReal ((A * Real.rpow 3 (-(j : ℝ))) ^ 2)) := by
      gcongr
      convert cubeBesovOverlappingPositiveVectorDepthAverage_toField_le_of_overlapPoincare
        (cubeVectorH1OverlapPoincareConstant_nonneg d) (cubeVectorH1OverlapPoincareEstimate d)
        (originCube d 0) j G using 2
      exact mul_right_comm _ _ _
    _ = _ := by
      rw [mul_left_comm, scale_weight_term, mul_assoc]
      rfl

private def overlapGradientConstant (d : ℕ) : ℝ≥0∞ :=
  (d : ℝ≥0∞) * ENNReal.ofReal (cubeVectorH1OverlapPoincareConstant d) *
      ((1 - ENNReal.ofReal (Real.rpow 3 (-(7 / 4 : ℝ))))⁻¹) ^ (1 / 2 : ℝ)

private theorem overlapGradientConstant_lt_top (d : ℕ) : overlapGradientConstant d < ∞ := by
  have hr : ENNReal.ofReal (Real.rpow 3 (-(7 / 4 : ℝ))) < 1 :=
    ENNReal.ofReal_lt_one.mpr (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num))
  apply ENNReal.mul_lt_top (ENNReal.mul_lt_top (ENNReal.natCast_lt_top d) ENNReal.ofReal_lt_top)
  exact ENNReal.rpow_lt_top_of_nonneg (by norm_num)
    (ENNReal.inv_ne_top.mpr (tsub_pos_of_lt hr).ne')

private theorem overlap_seminorm_le {d : ℕ} (G : CubeVectorH1Function (originCube d 0)) :
    cubeEuclideanPositiveBesovOverlapESeminorm (originCube d 0)
      necasOrder FiniteLpExponent.two G.toField ≤
      overlapGradientConstant d * ENNReal.ofReal G.relativeGradientCoordL2NormSum := by
  have h := ENNReal.rpow_le_rpow (overlap_energy_le G) (by norm_num : 0 ≤ (1 / 2 : ℝ))
  rw [← cubeEuclideanPositiveBesovOverlapESeminorm_rpow_eq_powerEnergy] at h
  norm_num only [FiniteLpExponent.two_exponent, ENNReal.toReal_ofNat] at h
  rw [← ENNReal.rpow_mul] at h
  norm_num only [show (2 : ℝ) * (1 / 2 : ℝ) = 1 by norm_num, ENNReal.rpow_one] at h
  rw [ENNReal.ofReal_pow (mul_nonneg (cubeVectorH1OverlapPoincareConstant_nonneg d)
    G.relativeGradientCoordL2NormSum_nonneg), ENNReal.ofReal_mul
      (cubeVectorH1OverlapPoincareConstant_nonneg d)] at h
  simp_rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : 0 ≤ (1 / 2 : ℝ)),
    ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul,
    show (↑(2 : ℕ) : ℝ) * (1 / 2 : ℝ) = 1 by norm_num, ENNReal.rpow_one] at h
  simpa only [overlapGradientConstant, mul_assoc, mul_comm, mul_left_comm] using h

/-- At order 1/8 the normalized Euclidean fractional seminorm on the unit cube
is controlled by the H¹ gradient size. -/
theorem exists_necas_unit_eseminorm_le_gradient (d : ℕ) [NeZero d] :
    ∃ C : ℝ≥0∞, C < ∞ ∧ ∀ (G : CubeVectorH1Function (originCube d 0)),
      cubeEuclideanWspESeminorm (originCube d 0) necasOrder FiniteLpExponent.two G.toField ≤
        C * ENNReal.ofReal G.relativeGradientCoordL2NormSum := by
  refine ⟨cubeEuclideanWspOverlapDimensionConstant d * overlapGradientConstant d,
    ENNReal.mul_lt_top (cubeEuclideanWspOverlapDimensionConstant_lt_top d)
      (overlapGradientConstant_lt_top d), ?_⟩
  intro G
  let F : CubeEuclideanLpField (originCube d 0) FiniteLpExponent.two :=
    ⟨G.toField, by
      rw [FiniteLpExponent.two_exponent, memLp_piLp_iff]
      exact fun i => (G.coord i).memL2_normalizedCubeMeasure⟩
  refine (cubeEuclideanWsp_le_dimensionConstant_mul_overlap _ _ _ F).trans ?_
  rw [mul_assoc]
  exact mul_le_mul_right (overlap_seminorm_le G) _

end

end SpontaneousStochasticity.FractionalNecas
