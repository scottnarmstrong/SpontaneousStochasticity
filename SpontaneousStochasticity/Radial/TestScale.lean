module

public import SpontaneousStochasticity.Radial.Pairings
import Homogenization.Sobolev.Fractional.EuclideanWspNegativeLocalization

/-! # Scaling the smooth tests in the radial flux pairing -/

public section

namespace SpontaneousStochasticity.Radial

open Homogenization MeasureTheory FractionalNecas
open scoped ENNReal

private theorem radial_test_scale_inv {d : ℕ} (z : Vec d) (r : ℝ) (s : FractionalOrder)
    (g : CubeEuclideanWspSmoothTest (originCube d 0) s FiniteLpExponent.two)
    {t : ℝ} (ht : 0 < t) (hg : necasCubeTestENorm s z r g.toField ≤ ENNReal.ofReal t) :
    necasCubeTestENorm s z r (g.scale t⁻¹).toField ≤ 1 := by
  change (ENNReal.ofReal r) ^ (-s.1) *
    necasUnitTestENorm s (fun x => t⁻¹ • g.toField (necasCubeAffine z r x)) ≤ 1
  rw [necas_unit_test_enorm_smul, Real.enorm_eq_ofReal (inv_nonneg.mpr ht.le),
    ← mul_left_comm, ENNReal.ofReal_inv_of_pos ht]
  exact (mul_le_mul_right hg _).trans_eq
    (ENNReal.inv_mul_cancel (ENNReal.ofReal_ne_zero_iff.mpr ht) ENNReal.ofReal_ne_top)

private theorem radial_scaled_pair {d : ℕ} (z : Vec d) (r : ℝ) (s : FractionalOrder)
    (F : Vec d → Vec d) (g : CubeEuclideanWspSmoothTest (originCube d 0) s FiniteLpExponent.two)
    {t : ℝ} (ht : 0 < t) (D : ℝ≥0∞)
    (h : ENNReal.ofReal |∫ x, vecDot (F x) ((g.scale t⁻¹).toField x) ∂necasCubeMeasure z r| ≤ D) :
    ENNReal.ofReal |∫ x, vecDot (F x) (g.toField x) ∂necasCubeMeasure z r| ≤ D * ENNReal.ofReal t := by
  change ENNReal.ofReal |∫ x, vecDot (F x) (t⁻¹ • g.toField x) ∂necasCubeMeasure z r| ≤ D at h
  simp_rw [vecDot_smul_right] at h
  rw [integral_const_mul, abs_mul, abs_of_nonneg (inv_nonneg.mpr ht.le),
    ENNReal.ofReal_mul (inv_nonneg.mpr ht.le), ENNReal.ofReal_inv_of_pos ht] at h
  have h' := mul_le_mul_right h (ENNReal.ofReal t)
  rw [← mul_assoc, ENNReal.mul_inv_cancel (ENNReal.ofReal_ne_zero_iff.mpr ht) ENNReal.ofReal_ne_top,
    one_mul, mul_comm (ENNReal.ofReal t)] at h'
  exact h'

/-- The factor on the right is an upper bound on the positive norm of this
particular smooth test. Full flux tests may have nonzero average. -/
theorem radial_full_pair_le {d : ℕ} (z : Vec d) {r : ℝ} (hr : 0 < r)
    (s : FractionalOrder) (F : Vec d → Vec d)
    (g : CubeEuclideanWspSmoothTest (originCube d 0) s FiniteLpExponent.two)
    {t : ℝ} (ht : 0 < t) (hg : necasCubeTestENorm s z r g.toField ≤ ENNReal.ofReal t) :
    ENNReal.ofReal |∫ x, vecDot (F x) (g.toField x) ∂necasCubeMeasure z r| ≤
      necasCubeFullDualENorm s z r F * ENNReal.ofReal t :=
  radial_scaled_pair z r s F g ht _
    (radial_full_unit_pair_le z hr s F (g.scale t⁻¹) (radial_test_scale_inv z r s g ht hg))

/-- The same normalization for the gradient pairing, with the test mean
required to vanish. -/
theorem radial_meanFree_pair_le {d : ℕ} (z : Vec d) {r : ℝ} (hr : 0 < r)
    (s : FractionalOrder) (F : Vec d → Vec d)
    (g : CubeEuclideanWspSmoothTest (originCube d 0) s FiniteLpExponent.two)
    {t : ℝ} (ht : 0 < t) (hg : necasCubeTestENorm s z r g.toField ≤ ENNReal.ofReal t)
    (hmean : ∀ i, ∫ x, g.toField x i ∂necasCubeMeasure z r = 0) :
    ENNReal.ofReal |∫ x, vecDot (F x) (g.toField x) ∂necasCubeMeasure z r| ≤
      necasCubeMeanFreeDualENorm s z r F * ENNReal.ofReal t := by
  apply radial_scaled_pair z r s F g ht
  apply radial_meanFree_unit_pair_le z hr s F (g.scale t⁻¹) (radial_test_scale_inv z r s g ht hg)
  intro i
  change (∫ x, t⁻¹ * g.toField x i ∂necasCubeMeasure z r) = 0
  rw [integral_const_mul, hmean, mul_zero]

end SpontaneousStochasticity.Radial
