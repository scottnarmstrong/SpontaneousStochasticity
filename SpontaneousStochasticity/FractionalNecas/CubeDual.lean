module

public import SpontaneousStochasticity.FractionalNecas.OpenCube
public import SpontaneousStochasticity.FractionalNecas.UnitDual
public import Homogenization.Sobolev.Fractional.EuclideanWspSmoothDualBesovBound

/-!
# Fractional duals on an open cube

In centered unit coordinates the normalized pairing has no volume factor.
The positive test norm scales by r^(-s), so the negative dual scales by r^s.
Here r is the side length of the open cube.
-/

public section

namespace SpontaneousStochasticity.FractionalNecas

open Homogenization Homogenization.CubeCalderonZygmund Homogenization.Book.Ch03.ABK26 MeasureTheory
open scoped ENNReal

noncomputable section

/-- The full normalized fractional dual on the open cube with center z and side r. -/
@[expose] def necasCubeFullDualENorm {d : ℕ} (s : FractionalOrder) (z : Vec d) (r : ℝ)
    (F : Vec d → Vec d) : ℝ≥0∞ :=
  (ENNReal.ofReal r) ^ s.1 * necasUnitFullDualENorm s (F ∘ necasCubeAffine z r)

/-- The normalized fractional dual on the same cube with zero-mean tests. -/
@[expose] def necasCubeMeanFreeDualENorm {d : ℕ} (s : FractionalOrder) (z : Vec d) (r : ℝ)
    (F : Vec d → Vec d) : ℝ≥0∞ :=
  (ENNReal.ofReal r) ^ s.1 * necasUnitMeanFreeDualENorm s (F ∘ necasCubeAffine z r)

/-- The normalized positive test norm in affine unit-cube coordinates. -/
@[expose] def necasCubeTestENorm {d : ℕ} (s : FractionalOrder) (z : Vec d) (r : ℝ)
    (g : Vec d → Vec d) : ℝ≥0∞ :=
  (ENNReal.ofReal r) ^ (-s.1) * necasUnitTestENorm s (g ∘ necasCubeAffine z r)

/-- The normalized square-integrable field regarded in the unit-cube frame. -/
@[expose] def necasCubePullbackLpField {d : ℕ} (z : Vec d) (r : ℝ) (F : Vec d → Vec d)
    (hF : MemLp (fun x => HilbertVec.ofVec (F x)) 2 (necasCubeMeasure z r)) :
    CubeEuclideanLpField (originCube d 0) FiniteLpExponent.two :=
  ⟨F ∘ necasCubeAffine z r, hF.comp_measurePreserving (necas_cube_affine_measurePreserving z r)⟩

/-- Changing coordinates preserves the normalized integral. -/
theorem integral_necas_cube_affine {d : ℕ} (z : Vec d) {r : ℝ} (hr : 0 < r)
    (f : Vec d → ℝ) :
    (∫ x, f (necasCubeAffine z r x) ∂normalizedCubeMeasure (originCube d 0)) =
      ∫ x, f x ∂necasCubeMeasure z r :=
  (necas_cube_affine_measurePreserving z r).integral_comp
    (axisCubeAffineMeasurableEquiv (necasCubeCorner z r) hr.ne').measurableEmbedding f

theorem necas_cube_meanFree_le_full {d : ℕ} (s : FractionalOrder) (z : Vec d) (r : ℝ)
    (F : Vec d → Vec d) :
    necasCubeMeanFreeDualENorm s z r F ≤ necasCubeFullDualENorm s z r F :=
  mul_le_mul_right (necas_unit_meanFree_le_full s _) _

theorem necas_cube_full_dual_lt_top {d : ℕ} (s : FractionalOrder) (z : Vec d) (r : ℝ)
    (F : Vec d → Vec d)
    (hF : MemLp (fun x => HilbertVec.ofVec (F x)) 2 (necasCubeMeasure z r)) :
    necasCubeFullDualENorm s z r F < ∞ :=
  ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg s.2.1.le ENNReal.ofReal_ne_top)
    (necas_unit_full_dual_lt_top s _ (necasCubePullbackLpField z r F hF).euclideanMemLp)

/-- On zero-mean data the full dual is controlled by the dual on centered tests. -/
theorem necas_cube_full_le_meanFree_of_mean_zero {d : ℕ} (s : FractionalOrder)
    (z : Vec d) {r : ℝ} (hr : 0 < r) (F : Vec d → Vec d)
    (hF : MemLp (fun x => HilbertVec.ofVec (F x)) 2 (necasCubeMeasure z r))
    (hmean : ∀ i, ∫ x, F x i ∂necasCubeMeasure z r = 0) :
    necasCubeFullDualENorm s z r F ≤ 4 * necasCubeMeanFreeDualENorm s z r F := by
  let G := necasCubePullbackLpField z r F hF
  have hmeanUnit (i : Fin d) :
      ∫ x, G.toField x i ∂normalizedCubeMeasure (originCube d 0) = 0 :=
    (integral_necas_cube_affine z hr (fun x => F x i)).trans (hmean i)
  have h := (necas_unit_full_le_power_dual s G).trans
    (necas_unit_power_dual_le_meanFree s G hmeanUnit)
  unfold necasCubeFullDualENorm necasCubeMeanFreeDualENorm
  rw [mul_left_comm]
  exact mul_le_mul_right h _

/-- CoarseGraining's negative Besov bound in the normalized unit frame, with
the physical dual's dilation factor restored. -/
theorem necas_cube_full_dual_le_negative_besov_pullback {d : ℕ} (s : FractionalOrder)
    (z : Vec d) (r : ℝ) (F : Vec d → Vec d)
    (hF : MemLp (fun x => HilbertVec.ofVec (F x)) 2 (necasCubeMeasure z r)) :
    necasCubeFullDualENorm s z r F ≤
      cubeEuclideanNegativeWspSmoothDualBesovConstant d * (ENNReal.ofReal r) ^ s.1 *
        cubeEuclideanNegativeBesovESeminorm (originCube d 0) s FiniteLpExponent.two
          (necasCubePullbackLpField z r F hF) := by
  let G := necasCubePullbackLpField z r F hF
  have h := (necas_unit_full_le_power_dual s G).trans
    (cubeEuclideanNegativeWspSmoothDualENorm_le_cubeEuclideanNegativeBesovESeminorm
      d (originCube d 0) s FiniteLpExponent.two G)
  rw [mul_assoc, mul_left_comm]
  exact mul_le_mul_right h _

end

end SpontaneousStochasticity.FractionalNecas
