module

public import Homogenization.Sobolev.Fractional.EuclideanWspSmoothDual
import Homogenization.Sobolev.Fractional.EuclideanWspNegativeLocalization
import Homogenization.Sobolev.Foundations.CubeCalderonZygmund.FiniteLpBelowTwo
import Mathlib.MeasureTheory.SpecificCodomains.WithLp

/-!
# Additive fractional test norms and their duals

ABK, Section 1, uses the sum of the fractional seminorm and the scaled
L² norm. On the unit cube the weight is one. Subtracting the test mean
preserves the fractional seminorm and costs at most a factor of two in L².
-/

public section

namespace SpontaneousStochasticity.FractionalNecas

open Homogenization MeasureTheory
open scoped ENNReal

noncomputable section

/-- The normalized additive positive fractional norm on the unit cube. -/
@[expose] def necasUnitTestENorm {d : ℕ} (s : FractionalOrder) (g : Vec d → Vec d) : ℝ≥0∞ :=
  (cubeBoundedMeasurableDomain (originCube d 0)).normalizedEuclideanLpENorm 2 g +
    cubeEuclideanWspESeminorm (originCube d 0) s FiniteLpExponent.two g

/-- The normalized full smooth-test dual on the unit cube. -/
@[expose] def necasUnitFullDualENorm {d : ℕ} (s : FractionalOrder)
    (F : Vec d → Vec d) : ℝ≥0∞ :=
  ⨆ g : {g : CubeEuclideanWspSmoothTest (originCube d 0) s FiniteLpExponent.two //
      necasUnitTestENorm s g.toField ≤ 1},
    ENNReal.ofReal |∫ x, vecDot (F x) (g.val.toField x) ∂normalizedCubeMeasure (originCube d 0)|

/-- The normalized smooth-test dual on the unit cube with zero-mean tests. -/
@[expose] def necasUnitMeanFreeDualENorm {d : ℕ} (s : FractionalOrder)
    (F : Vec d → Vec d) : ℝ≥0∞ :=
  ⨆ g : {g : CubeEuclideanWspSmoothTest (originCube d 0) s FiniteLpExponent.two //
      necasUnitTestENorm s g.toField ≤ 1 ∧ cubeAverageVec (originCube d 0) g.toField = 0},
    ENNReal.ofReal |∫ x, vecDot (F x) (g.val.toField x) ∂normalizedCubeMeasure (originCube d 0)|

private theorem unit_power_norm_eq {d : ℕ} (s : FractionalOrder) (g : Vec d → Vec d) :
    cubeEuclideanWspFullENorm (originCube d 0) s FiniteLpExponent.two g =
      (((cubeBoundedMeasurableDomain (originCube d 0)).normalizedEuclideanLpENorm 2 g) ^
          (2 : ℝ) +
        (cubeEuclideanWspESeminorm (originCube d 0) s FiniteLpExponent.two g) ^ (2 : ℝ)) ^
          (1 / 2 : ℝ) := by
  simp only [cubeEuclideanWspFullENorm, cubeEuclideanWspScalePowerWeight,
    cubeScaleFactor_originCube, zpow_zero, ENNReal.ofReal_one, ENNReal.one_rpow, one_mul,
    FiniteLpExponent.two_exponent, ENNReal.toReal_ofNat, one_div]

theorem necas_unit_power_norm_le_additive {d : ℕ} (s : FractionalOrder) (g : Vec d → Vec d) :
    cubeEuclideanWspFullENorm (originCube d 0) s FiniteLpExponent.two g ≤
      necasUnitTestENorm s g := by
  rw [unit_power_norm_eq, necasUnitTestENorm]
  let a := (cubeBoundedMeasurableDomain (originCube d 0)).normalizedEuclideanLpENorm 2 g
  let b := cubeEuclideanWspESeminorm (originCube d 0) s FiniteLpExponent.two g
  have h := ENNReal.rpow_le_rpow
    (ENNReal.add_rpow_le_rpow_add (p := (2 : ℝ)) a b (by norm_num))
    (by norm_num : 0 ≤ (1 / 2 : ℝ))
  rw [← ENNReal.rpow_mul] at h
  norm_num only [show (2 : ℝ) * (1 / 2 : ℝ) = 1 by norm_num, ENNReal.rpow_one] at h
  exact h

private theorem unit_additive_norm_le_two_mul_power {d : ℕ} (s : FractionalOrder)
    (g : Vec d → Vec d) :
    necasUnitTestENorm s g ≤
      2 * cubeEuclideanWspFullENorm (originCube d 0) s FiniteLpExponent.two g := by
  rw [unit_power_norm_eq, necasUnitTestENorm]
  let a := (cubeBoundedMeasurableDomain (originCube d 0)).normalizedEuclideanLpENorm 2 g
  let b := cubeEuclideanWspESeminorm (originCube d 0) s FiniteLpExponent.two g
  have left : a ≤ (a ^ (2 : ℝ) + b ^ (2 : ℝ)) ^ (1 / 2 : ℝ) := by
    have h := ENNReal.rpow_le_rpow (show a ^ (2 : ℝ) ≤ a ^ (2 : ℝ) + b ^ (2 : ℝ) from le_self_add)
      (by norm_num : 0 ≤ (1 / 2 : ℝ))
    rwa [← ENNReal.rpow_mul, show (2 : ℝ) * (1 / 2 : ℝ) = 1 by norm_num,
      ENNReal.rpow_one] at h
  have right : b ≤ (a ^ (2 : ℝ) + b ^ (2 : ℝ)) ^ (1 / 2 : ℝ) := by
    have h := ENNReal.rpow_le_rpow (show b ^ (2 : ℝ) ≤ a ^ (2 : ℝ) + b ^ (2 : ℝ) from le_add_self)
      (by norm_num : 0 ≤ (1 / 2 : ℝ))
    rwa [← ENNReal.rpow_mul, show (2 : ℝ) * (1 / 2 : ℝ) = 1 by norm_num,
      ENNReal.rpow_one] at h
  simpa only [two_mul] using add_le_add left right

theorem necas_unit_test_enorm_smul {d : ℕ} (s : FractionalOrder) (c : ℝ)
    (g : Vec d → Vec d) :
    necasUnitTestENorm s (fun x => c • g x) = ‖c‖ₑ * necasUnitTestENorm s g := by
  simp only [necasUnitTestENorm,
    ← FiniteLpExponent.two_exponent,
    negativeLocalization_normalizedLp_smul, negativeLocalization_eSeminorm_smul, mul_add]

theorem necas_unit_euclideanLpENorm_eq {d : ℕ} (Q : TriadicCube d) (g : Vec d → Vec d)
    (hg : MemLp (fun x => HilbertVec.ofVec (g x)) 2 (normalizedCubeMeasure Q)) :
    (cubeBoundedMeasurableDomain Q).normalizedEuclideanLpENorm 2 g =
      eLpNorm (fun x => HilbertVec.ofVec (g x)) 2 (normalizedCubeMeasure Q) := by
  unfold BoundedMeasurableDomain.normalizedEuclideanLpENorm
    BoundedMeasurableDomain.normalizedLpENorm
  rw [cubeBoundedMeasurableDomain_normalizedVolume_eq_normalizedCubeMeasure]
  simp only [euclideanNorm_eq_norm_ofVec, eLpNorm_norm _ hg.aestronglyMeasurable]

private theorem unit_centered_lp_le {d : ℕ} (g : Vec d → Vec d)
    (hg : MemLp (fun x => HilbertVec.ofVec (g x)) 2 (normalizedCubeMeasure (originCube d 0))) :
    (cubeBoundedMeasurableDomain (originCube d 0)).normalizedEuclideanLpENorm 2
        (fun x => g x - cubeAverageVec (originCube d 0) g) ≤
      2 * (cubeBoundedMeasurableDomain (originCube d 0)).normalizedEuclideanLpENorm 2 g := by
  let Q : TriadicCube d := originCube d 0
  let μ := normalizedCubeMeasure Q
  let : IsProbabilityMeasure μ := ⟨normalizedCubeMeasure_apply_univ Q⟩
  let f : Vec d → HilbertVec d := fun x => HilbertVec.ofVec (g x)
  let m := HilbertVec.ofVec (cubeAverageVec Q g)
  have heq : (fun x => HilbertVec.ofVec (g x - cubeAverageVec Q g)) = fun x => f x - m := by
    funext x
    exact (HilbertVec.ofVecL d).map_sub _ _
  rw [necas_unit_euclideanLpENorm_eq _ _ (by rw [heq]; exact hg.sub (memLp_const _)),
    necas_unit_euclideanLpENorm_eq _ _ hg, heq]
  have hmean : m = ∫ x, f x ∂μ := by
    apply HilbertVec.ext
    intro i
    simp only [m, f, μ, HilbertVec.ofVec, cubeAverageVec,
      cubeAverage_eq_integral_normalizedCubeMeasure]
    exact (eval_integral_piLp (fun j => (hg.integrable (by norm_num)).eval_piLp j) i).symm
  have hm : ‖m‖ₑ ≤ eLpNorm f 2 μ := by
    calc
      _ = ‖∫ x, f x ∂μ‖ₑ := congrArg _ hmean
      _ ≤ ∫⁻ x, ‖f x‖ₑ ∂μ := enorm_integral_le_lintegral_enorm _
      _ = eLpNorm f 1 μ := (eLpNorm_one_eq_lintegral_enorm hg.aestronglyMeasurable).symm
      _ ≤ _ := eLpNorm_le_eLpNorm_of_exponent_le (by norm_num)
  calc
    _ ≤ eLpNorm f 2 μ + eLpNorm (fun _ : Vec d => m) 2 μ := eLpNorm_sub_le (by norm_num)
    _ ≤ 2 * eLpNorm f 2 μ := by
      rw [eLpNorm_const' _ (by norm_num) (by norm_num), two_mul]
      simpa only [measure_univ, ENNReal.one_rpow, mul_one] using add_le_add_right hm (eLpNorm f 2 μ)

private theorem unit_centered_test_norm_le {d : ℕ} (s : FractionalOrder)
    (g : CubeEuclideanWspSmoothTest (originCube d 0) s FiniteLpExponent.two) :
    necasUnitTestENorm s (fun x => g.toField x - cubeAverageVec (originCube d 0) g.toField) ≤
      2 * necasUnitTestENorm s g.toField := by
  unfold necasUnitTestENorm
  have hk : cubeEuclideanWspKernel s FiniteLpExponent.two
      (fun x => g.toField x - cubeAverageVec (originCube d 0) g.toField) =
      cubeEuclideanWspKernel s FiniteLpExponent.two g.toField := by
    funext xy
    simp only [cubeEuclideanWspKernel_apply, sub_sub_sub_cancel_right]
  rw [cubeEuclideanWspESeminorm, hk, ← cubeEuclideanWspESeminorm, mul_add]
  exact add_le_add (unit_centered_lp_le _ g.euclideanMemLp_two)
    (by simpa only [one_mul] using
      mul_le_mul_left (show (1 : ℝ≥0∞) ≤ 2 by norm_num) _)

theorem necas_unit_meanFree_le_full {d : ℕ} (s : FractionalOrder) (F : Vec d → Vec d) :
    necasUnitMeanFreeDualENorm s F ≤ necasUnitFullDualENorm s F := by
  unfold necasUnitMeanFreeDualENorm necasUnitFullDualENorm
  exact iSup_le fun g => le_iSup_of_le ⟨g.val, g.property.1⟩ le_rfl

/-- The full unit-cube dual is finite for a represented L² field. -/
theorem necas_unit_full_dual_lt_top {d : ℕ} (s : FractionalOrder) (F : Vec d → Vec d)
    (hF : MemLp (fun x => HilbertVec.ofVec (F x)) 2 (normalizedCubeMeasure (originCube d 0))) :
    necasUnitFullDualENorm s F < ∞ := by
  let Q : TriadicCube d := originCube d 0
  refine lt_of_le_of_lt ?_ hF.eLpNorm_lt_top
  unfold necasUnitFullDualENorm
  refine iSup_le fun g => ?_
  have hLp : eLpNorm (fun x => HilbertVec.ofVec (g.val.toField x)) 2
      (normalizedCubeMeasure Q) ≤ 1 := by
    rw [← necas_unit_euclideanLpENorm_eq Q _ g.val.euclideanMemLp_two]
    exact le_trans le_self_add g.property
  have hpair := CubeCalderonZygmund.INTERNAL.abs_integral_vecDot_le_eLpNorm_toReal_mul
    hF g.val.euclideanMemLp_two
  have h := ENNReal.ofReal_le_ofReal hpair
  rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hF.eLpNorm_lt_top.ne,
    ENNReal.ofReal_toReal g.val.euclideanMemLp_two.eLpNorm_lt_top.ne] at h
  exact h.trans (by simpa only [mul_one] using mul_le_mul_right hLp _)

theorem necas_unit_full_le_power_dual {d : ℕ} (s : FractionalOrder)
    (F : CubeEuclideanLpField (originCube d 0) FiniteLpExponent.two) :
    necasUnitFullDualENorm s F.toField ≤
      cubeEuclideanNegativeWspSmoothDualENorm (originCube d 0) s FiniteLpExponent.two F := by
  unfold necasUnitFullDualENorm cubeEuclideanNegativeWspSmoothDualENorm
  rw [FiniteLpExponent.conjugate_two]
  exact iSup_le fun g => le_iSup_of_le
    ⟨g.val, (necas_unit_power_norm_le_additive s _).trans g.property⟩ le_rfl

/-- With zero-mean represented field, the power-norm dual is bounded by the
additive dual on centered tests. The factor four includes both comparisons
of the positive test norms. -/
theorem necas_unit_power_dual_le_meanFree {d : ℕ} (s : FractionalOrder)
    (F : CubeEuclideanLpField (originCube d 0) FiniteLpExponent.two)
    (hmean : ∀ i, ∫ x, F.toField x i ∂normalizedCubeMeasure (originCube d 0) = 0) :
    cubeEuclideanNegativeWspSmoothDualENorm (originCube d 0) s FiniteLpExponent.two F ≤
      4 * necasUnitMeanFreeDualENorm s F.toField := by
  let Q : TriadicCube d := originCube d 0
  let : IsProbabilityMeasure (normalizedCubeMeasure (originCube d 0)) :=
    ⟨normalizedCubeMeasure_apply_univ Q⟩
  have hquarter : ENNReal.ofReal (1 / 4) * 4 = 1 := by
    rw [← ENNReal.ofReal_ofNat (n := 4), ← ENNReal.ofReal_mul (by norm_num)]
    norm_num
  rw [cubeEuclideanNegativeWspSmoothDualENorm, FiniteLpExponent.conjugate_two]
  apply iSup_le
  intro g
  let c := cubeAverageVec Q g.val.toField
  let h : CubeEuclideanWspSmoothTest Q s FiniteLpExponent.two :=
    ⟨fun x => (1 / 4 : ℝ) • (g.val.toField x - c),
      (g.val.contDiff.sub contDiff_const).const_smul _⟩
  have hunit : necasUnitTestENorm s h.toField ≤ 1 := by
    change necasUnitTestENorm s (fun x => (1 / 4 : ℝ) • (g.val.toField x - c)) ≤ 1
    rw [necas_unit_test_enorm_smul]
    calc
      _ ≤ ‖(1 / 4 : ℝ)‖ₑ * (2 * necasUnitTestENorm s g.val.toField) :=
        mul_le_mul_right (unit_centered_test_norm_le s g.val) _
      _ ≤ ‖(1 / 4 : ℝ)‖ₑ * (2 * (2 * (1 : ℝ≥0∞))) :=
        mul_le_mul_right (mul_le_mul_right
          ((unit_additive_norm_le_two_mul_power s _).trans (mul_le_mul_right g.property 2)) 2) _
      _ = 1 := by
        rw [show (2 : ℝ≥0∞) * (2 * 1) = 4 by norm_num]
        simpa [← ofReal_norm] using hquarter
  have hc : ∀ i, c i = ∫ x, g.val.toField x i ∂normalizedCubeMeasure Q := by
    intro i
    exact cubeAverage_eq_integral_normalizedCubeMeasure Q _
  have hzero : cubeAverageVec Q h.toField = 0 := by
    ext i
    change cubeAverage Q (fun x => (1 / 4 : ℝ) * (g.val.toField x i - c i)) = 0
    rw [cubeAverage_eq_integral_normalizedCubeMeasure, integral_const_mul,
      integral_sub ((g.val.euclideanMemLp_two.eval_piLp i).integrable (by norm_num))
        (integrable_const _), integral_const, probReal_univ, one_smul, ← hc, sub_self, mul_zero]
  have hFp (i : Fin d) : MemLp (fun x => F.toField x i) 2 (normalizedCubeMeasure Q) :=
    F.euclideanMemLp.eval_piLp i
  have hconst : ∫ x, vecDot (F.toField x) c ∂normalizedCubeMeasure Q = 0 := by
    unfold vecDot
    rw [integral_finsetSum _ (fun i _ => ((hFp i).integrable (by norm_num)).mul_const _)]
    simp_rw [integral_mul_const]
    have hmeanQ : ∀ i, ∫ x, F.toField x i ∂normalizedCubeMeasure Q = 0 := hmean
    simp only [hmeanQ, zero_mul, Finset.sum_const_zero]
  have hpair : (∫ x, vecDot (F.toField x) (h.toField x) ∂normalizedCubeMeasure Q) =
      (1 / 4 : ℝ) * cubeEuclideanNormalizedSmoothPairing F g.val := by
    have heq (x : Vec d) : vecDot (F.toField x) (g.val.toField x - c) =
        vecDot (F.toField x) (g.val.toField x) - vecDot (F.toField x) c := by
      simp only [vecDot, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]
    have hInt : Integrable (fun x => vecDot (F.toField x) c) (normalizedCubeMeasure Q) := by
      unfold vecDot
      exact integrable_finsetSum _ fun i _ => ((hFp i).integrable (by norm_num)).mul_const _
    change (∫ x, vecDot (F.toField x) ((1 / 4 : ℝ) • (g.val.toField x - c))
      ∂normalizedCubeMeasure Q) = _
    simp_rw [vecDot_smul_right, heq]
    rw [integral_const_mul, integral_sub (cubeEuclideanNormalizedSmoothPairing_integrable F g.val)
      hInt, hconst, sub_zero, cubeEuclideanNormalizedSmoothPairing]
  have hbound := le_iSup (fun g : {g : CubeEuclideanWspSmoothTest Q s FiniteLpExponent.two //
      necasUnitTestENorm s g.toField ≤ 1 ∧ cubeAverageVec Q g.toField = 0} =>
      ENNReal.ofReal |∫ x, vecDot (F.toField x) (g.val.toField x) ∂normalizedCubeMeasure Q|)
      ⟨h, hunit, hzero⟩
  change ENNReal.ofReal |∫ x, vecDot (F.toField x) (h.toField x) ∂normalizedCubeMeasure Q| ≤
    necasUnitMeanFreeDualENorm s F.toField at hbound
  rw [hpair, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 4),
    ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 1 / 4)] at hbound
  calc
    _ = 4 * (ENNReal.ofReal (1 / 4) * ENNReal.ofReal
        |cubeEuclideanNormalizedSmoothPairing F g.val|) := by
      rw [← mul_assoc, ← ENNReal.ofReal_ofNat (n := 4), ← ENNReal.ofReal_mul (by norm_num)]
      norm_num
    _ ≤ _ := mul_le_mul_right hbound _

end

end SpontaneousStochasticity.FractionalNecas
