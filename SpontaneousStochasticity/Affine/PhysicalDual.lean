module

public import SpontaneousStochasticity.Affine.UnitDual
import SpontaneousStochasticity.Affine.ScaleNorm
import Homogenization.Book.Ch02.Theorems.Dilation
import Homogenization.Book.Ch03.Theorems.PublicInternalBridges.CoeffField
import SpontaneousStochasticity.ZeroTraceNegativeNorm.CubeTransport

/-!
# The normalized fractional dual on a translated triadic cube

Translate to the centered coarse-graining coordinates, then dilate to unit
side length. The scale weight of the physical dual cancels in the
normalized estimate.
-/

public section

namespace SpontaneousStochasticity.Affine

open Homogenization Homogenization.Book MeasureTheory
open SpontaneousStochasticity.FractionalNecas
open Algsuperdiff.Section4.Provider.ExcessDecay
open scoped ENNReal

/-- On any translated triadic cube, the scale-normalized mean-free fractional
dual is bounded by the negative Besov seminorm in centered coordinates. -/
theorem affine_scaled_fractional_dual_le {d : ℕ} (z : Vec d) (n : ℤ)
    (F : Vec d → Vec d)
    (hF : MemLp (fun x => HilbertVec.ofVec (F x)) 2 (necasCubeMeasure z ((3 : ℝ) ^ n))) :
    (ENNReal.ofReal ((3 : ℝ) ^ n)) ^ (-(1 / 8 : ℝ)) *
      necasCubeMeanFreeDualENorm necasOrder z ((3 : ℝ) ^ n) F ≤
      cubeEuclideanNegativeWspSmoothDualBesovConstant d *
        ENNReal.ofReal (cubeBesovNegativeVectorSeminormTwo (originCube d n)
          (1 / 8) (fun x => F (x + z))) := by
  let r : ℝ := (3 : ℝ) ^ n
  have hr : 0 < r := zpow_pos (by norm_num) _
  let G := necasCubePullbackLpField z r F hF
  have hdilate : Ch02.dilateCube (-n) (originCube d n) = originCube d 0 := by
    simp [Ch02.dilateCube, originCube]
  have hundilate (x : Vec d) : Ch02.undilateVec (-n) x = r • x := by
    simp [Ch02.undilateVec, Ch02.triadicDilationFactor, zpow_neg, r]
  have hfield : G.toField = (fun x => F (x + z)) ∘ Ch02.undilateVec (-n) := by
    funext x
    change F (necasCubeAffine z r x) = F (Ch02.undilateVec (-n) x + z)
    rw [necas_cube_affine_apply, hundilate]
  have hseminorm :
      cubeBesovNegativeVectorSeminormTwo (originCube d 0) necasOrder.1 G.toField =
        cubeBesovNegativeVectorSeminormTwo (originCube d n) (1 / 8) (fun x => F (x + z)) := by
    rw [hfield, ← hdilate, affine_negative_besov_dilate]
    rfl
  change (ENNReal.ofReal r) ^ (-(1 / 8 : ℝ)) *
    necasCubeMeanFreeDualENorm necasOrder z r F ≤ _
  rw [necasCubeMeanFreeDualENorm, ← mul_assoc, ← ENNReal.rpow_add _ _
    (ENNReal.ofReal_ne_zero_iff.mpr hr) ENNReal.ofReal_ne_top,
    show -(1 / 8 : ℝ) + necasOrder.1 = 0 by norm_num [necasOrder],
    ENNReal.rpow_zero, one_mul]
  have hbound := (necas_unit_meanFree_le_full necasOrder G.toField).trans
    ((necas_unit_full_le_power_dual necasOrder G).trans
      (Homogenization.cubeEuclideanNegativeWspSmoothDualENorm_le_cubeEuclideanNegativeBesovESeminorm
        d (originCube d 0) necasOrder FiniteLpExponent.two G))
  exact hbound.trans (by
    rw [← hseminorm]
    exact mul_le_mul_right (affine_unit_negative_besov_le necasOrder G) _)

private theorem affine_mean_free_dual_smul {d : ℕ} (s : FractionalOrder) (z : Vec d) (r : ℝ)
    (F : Vec d → Vec d) {c : ℝ} (hc : 0 ≤ c) :
    necasCubeMeanFreeDualENorm s z r (fun x => c • F x) =
      ENNReal.ofReal c * necasCubeMeanFreeDualENorm s z r F := by
  have hunit : necasUnitMeanFreeDualENorm s ((fun x => c • F x) ∘ necasCubeAffine z r) =
      ENNReal.ofReal c * necasUnitMeanFreeDualENorm s (F ∘ necasCubeAffine z r) := by
    unfold necasUnitMeanFreeDualENorm
    rw [ENNReal.mul_iSup]
    congr 1
    funext g
    simp only [Function.comp_apply, vecDot_smul_left, integral_const_mul, abs_mul,
      abs_of_nonneg hc, ENNReal.ofReal_mul hc]
  rw [necasCubeMeanFreeDualENorm, hunit, necasCubeMeanFreeDualENorm, mul_left_comm]

/-- At every positive reference value, the order-1/16 defect controls the
order-minus-one-eighth physical gradient dual on centered triadic cubes. -/
theorem exists_triadic_homogeneous_fractional_endpoint (d : ℕ) [NeZero d] :
    ∃ C : ℝ≥0∞, C < ∞ ∧ ∀ (n : ℤ) (a : Ch03.CoeffFamily d) (s₀ : ℝ) (hs₀ : 0 < s₀),
      let Q := originCube d n
      ∀ (w : Ch03.CoarseGrainingComparisonDatum Q a
        (scalarComparator (d := d) hs₀) 0),
        ENNReal.ofReal s₀ * ((ENNReal.ofReal ((3 : ℝ) ^ n)) ^ (-(1 / 8 : ℝ)) *
          necasCubeMeanFreeDualENorm necasOrder 0 ((3 : ℝ) ^ n)
            (fun x => w.u.grad x - w.v.grad x)) ≤
          C * ENNReal.ofReal (Real.sqrt s₀ *
            Ch02.HomogenizationErrorOnCube Q (1 / 16) .infinity (.finite 1) a (scalarMatrix s₀) *
              Real.sqrt (cubeAverage Q (coefficientEnergyDensity (Ch03.publicCoeffField Q a) w.u.grad))) := by
  obtain ⟨C, hC, hCest⟩ := exists_scaled_homogeneous_negative_besov_endpoint d
  let K := cubeEuclideanNegativeWspSmoothDualBesovConstant d
  refine ⟨K * ENNReal.ofReal C, ENNReal.mul_lt_top
    (cubeEuclideanNegativeWspSmoothDualBesovConstant_lt_top d) ENNReal.ofReal_lt_top, ?_⟩
  intro n a s₀ hs₀
  dsimp only
  intro w
  let Q := originCube d n
  let r : ℝ := (3 : ℝ) ^ n
  let F := fun x => w.u.grad x - w.v.grad x
  let G := fun x => s₀ • F x
  have hr : 0 < r := zpow_pos (by norm_num) _
  have hQ : openCube (0 : Vec d) r = (Ch02.cubeDomain Q : Set (Vec d)) := by
    rw [Ch02.cubeDomain_coe, ZeroTraceNegativeNorm.openCube_eq_translateSet_originCube,
      translateSet_zero]
  have hF : MemVectorL2 (Ch02.cubeDomain Q) F :=
    w.u.grad_memVectorL2.sub w.v.grad_memVectorL2
  have hG : MemVectorL2 (Ch02.cubeDomain Q) G := hF.const_smul s₀
  have hGn : MemLp (fun x => HilbertVec.ofVec (G x)) 2 (necasCubeMeasure 0 r) := by
    rw [necas_cube_measure_eq_restrict 0 hr, hQ]
    apply MemLp.smul_measure _ ENNReal.ofReal_ne_top
    simpa only [Function.comp_def, HilbertVec.ofVecL_apply] using
      (HilbertVec.ofVecL d).comp_memLp' hG
  have hsc := affine_scaled_fractional_dual_le 0 n G hGn
  change _ * necasCubeMeanFreeDualENorm necasOrder 0 r (fun x => s₀ • F x) ≤ _ at hsc
  rw [affine_mean_free_dual_smul _ _ _ _ hs₀.le, mul_left_comm _ (ENNReal.ofReal s₀)] at hsc
  simp only [add_zero] at hsc
  have hc := hCest Q a s₀ hs₀ w
  dsimp only at hc
  rw [Ch03.homogenizationErrorOnCube_publicCoeffField_infinity_one_eq_ch02 a Q _ _,
    mul_assoc C, mul_assoc C] at hc
  refine hsc.trans ?_
  rw [mul_assoc, ← ENNReal.ofReal_mul hC.le]
  exact mul_le_mul_right (ENNReal.ofReal_le_ofReal hc) K

end SpontaneousStochasticity.Affine
