module

public import SpontaneousStochasticity.FractionalNecas.SmoothTests
public import Homogenization.Book.Ch03.ABK26.FluxComparisonBridges
import Homogenization.PDE.DirichletRHS

/-! # Normalized full and centered test pairings -/

public section

namespace SpontaneousStochasticity.Radial

open Homogenization Homogenization.Book.Ch03.ABK26 MeasureTheory FractionalNecas
open scoped ENNReal

/-- The full negative dual bounds normalized pairings against the entire
smooth unit ball, including tests of nonzero average. -/
theorem radial_full_unit_pair_le {d : ℕ} (z : Vec d) {r : ℝ} (hr : 0 < r)
    (s : FractionalOrder) (F : Vec d → Vec d)
    (g : CubeEuclideanWspSmoothTest (originCube d 0) s FiniteLpExponent.two)
    (hg : necasCubeTestENorm s z r g.toField ≤ 1) :
    ENNReal.ofReal |∫ x, vecDot (F x) (g.toField x) ∂necasCubeMeasure z r| ≤
      necasCubeFullDualENorm s z r F := by
  rw [necas_cube_full_dual_eq_smooth_sup _ _ hr]
  exact le_iSup_of_le ⟨g, hg⟩ le_rfl

/-- The hatted dual bounds normalized pairings against the smooth unit tests
whose average vanishes in every coordinate. -/
theorem radial_meanFree_unit_pair_le {d : ℕ} (z : Vec d) {r : ℝ} (hr : 0 < r)
    (s : FractionalOrder) (F : Vec d → Vec d)
    (g : CubeEuclideanWspSmoothTest (originCube d 0) s FiniteLpExponent.two)
    (hg : necasCubeTestENorm s z r g.toField ≤ 1)
    (hmean : ∀ i, ∫ x, g.toField x i ∂necasCubeMeasure z r = 0) :
    ENNReal.ofReal |∫ x, vecDot (F x) (g.toField x) ∂necasCubeMeasure z r| ≤
      necasCubeMeanFreeDualENorm s z r F := by
  rw [necas_cube_meanFree_dual_eq_smooth_sup _ _ hr]
  exact le_iSup_of_le ⟨g, hg, hmean⟩ le_rfl

/-- The trace condition makes subtraction of any constant vector from the
test field harmless in the gradient pairing. Taking the normalized test
average gives the mean-free test used in the radial flux proof. -/
theorem radial_centered_gradient_pair_sub_const {d : ℕ} (k : ℤ)
    {w v : H1Function (openCubeSet (originCube d k))}
    (htrace : HasCenteredCubeH10Difference k w v) {g : Vec d → Vec d}
    (hg : MemVectorL2 (openCubeSet (originCube d k)) g) (c : Vec d) :
    (∫ x, vecDot (w.grad x - v.grad x) (g x - c) ∂normalizedCubeMeasure (originCube d k)) =
      ∫ x, vecDot (w.grad x - v.grad x) (g x) ∂normalizedCubeMeasure (originCube d k) := by
  obtain ⟨u, hgrad⟩ := htrace.exists_grad_ae_eq
  rw [normalizedCubeMeasure, cubeMeasure, volume_restrict_cubeSet_eq_volume_restrict_openCubeSet,
    integral_smul_measure, integral_smul_measure]
  congr 1
  calc
    _ = ∫ x in openCubeSet (originCube d k), vecDot (g x - c) (u.toH1Function.grad x) := by
      apply integral_congr_ae
      filter_upwards [hgrad] with x hx
      rw [hx, vecDot_comm]
    _ = ∫ x in openCubeSet (originCube d k), vecDot (g x) (u.toH1Function.grad x) :=
      integral_vecDot_sub_const_zeroTraceGrad_eq hg u c
    _ = _ := by
      apply integral_congr_ae
      filter_upwards [hgrad] with x hx
      rw [hx, vecDot_comm]

end SpontaneousStochasticity.Radial
