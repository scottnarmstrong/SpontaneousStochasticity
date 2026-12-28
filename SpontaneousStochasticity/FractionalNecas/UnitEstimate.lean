module

public import SpontaneousStochasticity.FractionalNecas.TestRegularity
public import SpontaneousStochasticity.FractionalNecas.UnitDual
import SpontaneousStochasticity.FractionalNecas.PoissonTest
import Homogenization.Sobolev.Foundations.ZeroTraceAverages
import Homogenization.Sobolev.Fractional.ContinuousInterpolation.ContinuousDiscreteKBridge
import Homogenization.Sobolev.Fractional.EuclideanWspSmoothDualFieldPairing

/-!
# Fractional Nečas estimate on the centered unit cube

The Dirichlet Poisson test turns the normalized squared L² norm into a gradient
pairing. The represented gradient of a zero-trace function has mean zero, so
the pairing estimate uses the dual on centered tests.
-/

public section

namespace SpontaneousStochasticity.FractionalNecas

open Homogenization MeasureTheory
open scoped ENNReal

private theorem unit_grad_has_mean_zero {d : ℕ}
    (u : H10Function (openCubeSet (originCube d 0))) (i : Fin d) :
    ∫ x, u.toH1Function.grad x i ∂normalizedCubeMeasure (originCube d 0) = 0 := by
  rw [normalizedCubeMeasure_originCube_zero_eq_volumeMeasureOn_openCubeSet]
  exact congrFun (IsPotentialZeroTraceOn.integral_eq_zero u.isPotentialZeroTraceOn) i

private theorem unit_poisson_test_pairing_le {d : ℕ}
    (u : H10Function (openCubeSet (originCube d 0)))
    (g : CubeEuclideanWspL2Field (originCube d 0) necasOrder FiniteLpExponent.two) :
    ENNReal.ofReal
        |∫ x, vecDot (u.toH1Function.grad x) (g.toField x)
          ∂normalizedCubeMeasure (originCube d 0)| ≤
      (4 * necasUnitMeanFreeDualENorm necasOrder u.toH1Function.grad) *
        necasUnitTestENorm necasOrder g.toField := by
  let Q : TriadicCube d := originCube d 0
  let F : CubeEuclideanLpField Q FiniteLpExponent.two :=
    ⟨u.toH1Function.grad, by
      rw [FiniteLpExponent.two_exponent, memLp_piLp_iff]
      exact fun i => u.toH1Function.grad_memL2_normalizedCubeMeasure i⟩
  let G : CubeEuclideanWspL2Field Q necasOrder FiniteLpExponent.two.conjugate :=
    ⟨⟨⟨g.toField, by simpa only [FiniteLpExponent.conjugate_two] using g.euclideanMemLp⟩,
      by simpa only [FiniteLpExponent.conjugate_two] using g.euclideanMemWsp⟩, g.euclideanMemL2⟩
  have h := ennreal_ofReal_abs_cubeEuclideanNormalizedFieldPairing_le F G
  change ENNReal.ofReal |∫ x, vecDot (u.toH1Function.grad x) (g.toField x)
      ∂normalizedCubeMeasure Q| ≤
    cubeEuclideanNegativeWspSmoothDualENorm Q necasOrder FiniteLpExponent.two F *
      cubeEuclideanWspFullENorm Q necasOrder FiniteLpExponent.two.conjugate g.toField at h
  rw [FiniteLpExponent.conjugate_two] at h
  refine h.trans ?_
  exact mul_le_mul' (necas_unit_power_dual_le_meanFree necasOrder F (unit_grad_has_mean_zero u))
    (necas_unit_power_norm_le_additive necasOrder g.toField)

/-- The normalized L² estimate on the unit cube, (C.7) in the paper of Armstrong, Bou-Rabee and
Kuusi, at p = 2 and s = 1/8. -/
theorem exists_necas_unit_l2_le_meanFree_dual (d : ℕ) [NeZero d] :
    ∃ C : ℝ≥0∞, 0 < C ∧ C < ∞ ∧
      ∀ u : H10Function (openCubeSet (originCube d 0)),
        eLpNorm u.toH1Function.toFun 2 (normalizedCubeMeasure (originCube d 0)) ≤
          C * necasUnitMeanFreeDualENorm necasOrder u.toH1Function.grad := by
  obtain ⟨C, hC, hCfin, htest⟩ := exists_necas_unit_poisson_test d
  refine ⟨4 * C, ENNReal.mul_pos (by norm_num) hC.ne', ENNReal.mul_lt_top (by norm_num) hCfin, ?_⟩
  intro u
  let Q : TriadicCube d := originCube d 0
  let L := eLpNorm u.toH1Function.toFun 2 (normalizedCubeMeasure Q)
  have hLfin : L ≠ ∞ := u.toH1Function.memL2_normalizedCubeMeasure.eLpNorm_lt_top.ne
  have hL : ENNReal.ofReal (cubeLpNorm Q 2 u.toH1Function.toFun) = L :=
    ENNReal.ofReal_toReal hLfin
  by_cases hLzero : L = 0
  · exact hLzero.trans_le zero_le
  obtain ⟨g, henergy, hg⟩ := htest u
  have htestNorm : necasUnitTestENorm necasOrder g.toField ≤ C * L := by
    rw [necasUnitTestENorm, necas_unit_euclideanLpENorm_eq Q _ g.euclideanMemL2, ← hL]
    exact hg
  have hsquare : L * L ≤
      (4 * C * necasUnitMeanFreeDualENorm necasOrder u.toH1Function.grad) * L := by
    calc
      _ = ENNReal.ofReal |∫ x, vecDot (u.toH1Function.grad x) (g.toField x)
          ∂normalizedCubeMeasure Q| := by
        rw [← henergy, abs_of_nonneg (sq_nonneg _),
          ENNReal.ofReal_pow (cubeLpNorm_nonneg Q 2 _), hL, pow_two]
      _ ≤ (4 * necasUnitMeanFreeDualENorm necasOrder u.toH1Function.grad) *
          necasUnitTestENorm necasOrder g.toField := unit_poisson_test_pairing_le u g
      _ ≤ (4 * necasUnitMeanFreeDualENorm necasOrder u.toH1Function.grad) *
          (C * L) := mul_le_mul_right htestNorm _
      _ = _ := by ac_rfl
  have h := mul_le_mul_left hsquare L⁻¹
  rwa [mul_assoc, mul_assoc, ENNReal.mul_inv_cancel hLzero hLfin, mul_one, mul_one] at h

end SpontaneousStochasticity.FractionalNecas
