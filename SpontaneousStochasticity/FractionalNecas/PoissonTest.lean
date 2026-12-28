module

public import SpontaneousStochasticity.FractionalNecas.TestRegularity
public import Homogenization.Sobolev.Foundations.CubeCalderonZygmund.FiniteLp
import SpontaneousStochasticity.FractionalNecas.Poisson
import Homogenization.Sobolev.Foundations.CubeCalderonZygmund.LocalScaledDatumEnergy
import Homogenization.Sobolev.Fractional.ContinuousInterpolation.ContinuousDiscreteKBridge
import Homogenization.Sobolev.Fractional.EuclideanWspLpMembership

/-!
# Dirichlet Poisson tests for the fractional Nečas estimate

Ported from nitromannitol/subdiffusive-process@4c6b8fa60357a07fd5713e5104a6cc70f8e432dc:
SubdiffusiveProcess/Besov/Necas.lean. The energy identity uses the Dirichlet
problem here, so the scalar load is the zero-trace function itself. The test
regularity is the order-1/8 fractional norm of the Dirichlet gradient.
-/

public section

namespace SpontaneousStochasticity.FractionalNecas

open Homogenization MeasureTheory
open scoped ENNReal

noncomputable section

private theorem unit_poisson_energy_pairing {d : ℕ}
    (u w : H10Function (openCubeSet (originCube d 0)))
    (hw : CubeDirichletWeakPoissonProblem (originCube d 0) w u.toH1Function.toFun) :
    (cubeLpNorm (originCube d 0) 2 u.toH1Function.toFun) ^ 2 =
      ∫ x, vecDot (u.toH1Function.grad x) (w.toH1Function.grad x)
        ∂normalizedCubeMeasure (originCube d 0) := by
  have hn := cubeLpNorm_two_eq_volume_inv_rpow_half_mul_norm_toScalarL2_openCubeSet
    (originCube d 0) u.toH1Function.memL2_normalizedCubeMeasure
  have hnorm : cubeLpNorm (originCube d 0) 2 u.toH1Function.toFun =
        ‖u.toH1Function.toScalarL2‖ := by
    change _ = ‖toScalarL2 u.toH1Function.memL2‖
    simpa only [cubeVolume_originCube_zero, inv_one, Real.one_rpow, one_mul] using hn
  rw [hnorm, normalizedCubeMeasure_originCube_zero_eq_volumeMeasureOn_openCubeSet]
  simp_rw [vecDot_comm (u.toH1Function.grad _) (w.toH1Function.grad _)]
  rw [show (∫ x, vecDot (w.toH1Function.grad x) (u.toH1Function.grad x)
      ∂volumeMeasureOn (openCubeSet (originCube d 0))) =
      ∫ x, u.toH1Function x * u.toH1Function x
        ∂volumeMeasureOn (openCubeSet (originCube d 0)) from hw u]
  rw [← inner_toScalarL2_eq_integral_mul u.toH1Function.memL2 u.toH1Function.memL2]
  exact (real_inner_self_eq_norm_sq u.toH1Function.toScalarL2).symm

private theorem unit_relative_gradient_eq_hessian {d : ℕ}
    {w : H1Function (openCubeSet (originCube d 0))}
    (H : HasWeakHessianOn (openCubeSet (originCube d 0)) w) :
    (CubeVectorH1Function.mk H.gradCoordH1Function).relativeGradientCoordL2NormSum =
      H.hessianCoordL2NormSum := by
  simp only [CubeVectorH1Function.relativeGradientCoordL2NormSum,
    cubeScaleFactor_originCube, zpow_zero, cubeVolume_originCube_zero, Real.sqrt_one,
    div_one, one_mul, CubeVectorH1Function.gradientCoordL2NormSum,
    HasWeakHessianOn.gradCoordH1Function_gradientCoordL2NormSum_eq,
    HasWeakHessianOn.hessianCoordL2NormSum]

private theorem unit_poisson_gradient_norm_le {d : ℕ} [NeZero d]
    (u w : H10Function (openCubeSet (originCube d 0)))
    (hw : CubeDirichletWeakPoissonProblem (originCube d 0) w u.toH1Function.toFun) :
    eLpNorm (fun x => HilbertVec.ofVec (w.toH1Function.grad x)) 2
        (normalizedCubeMeasure (originCube d 0)) ≤
      ENNReal.ofReal (CubeDirichletWeakPoissonProblem.originCubeZeroTraceH1HilbertCoerciveConstant d 0) *
        ENNReal.ofReal (cubeLpNorm (originCube d 0) 2 u.toH1Function.toFun) := by
  rw [normalizedCubeMeasure_originCube_zero_eq_volumeMeasureOn_openCubeSet]
  change eLpNorm (hilbertifyVecField w.toH1Function.grad) 2
      (volume.restrict (openCubeSet (originCube d 0))) ≤ _
  rw [CubeCalderonZygmund.eLpNorm_hilbertify_grad_two_eq_ofReal_norm_gradToHilbertVectorL2,
    ← ENNReal.ofReal_mul (CubeDirichletWeakPoissonProblem.originCubeZeroTraceH1HilbertCoerciveConstant_nonneg
      d 0)]
  apply ENNReal.ofReal_le_ofReal
  simpa only [cubeVolume_originCube_zero, Real.one_rpow, one_mul] using
    CubeDirichletWeakPoissonProblem.norm_gradToHilbertVectorL2_le_solverCubeLpNorm_exact
      hw u.toH1Function.memL2_normalizedCubeMeasure

/-- A dimension-uniform Dirichlet Poisson test for the normalized unit-cube
energy, with separate bounds for its L² norm and fractional seminorm. -/
theorem exists_necas_unit_poisson_test (d : ℕ) [NeZero d] :
    ∃ C : ℝ≥0∞, 0 < C ∧ C < ∞ ∧
      ∀ u : H10Function (openCubeSet (originCube d 0)),
        ∃ g : CubeEuclideanWspL2Field (originCube d 0) necasOrder FiniteLpExponent.two,
          (cubeLpNorm (originCube d 0) 2 u.toH1Function.toFun) ^ 2 =
            (∫ x, vecDot (u.toH1Function.grad x) (g.toField x)
              ∂normalizedCubeMeasure (originCube d 0)) ∧
          eLpNorm (fun x => HilbertVec.ofVec (g.toField x)) 2
              (normalizedCubeMeasure (originCube d 0)) +
            cubeEuclideanWspESeminorm (originCube d 0) necasOrder FiniteLpExponent.two
              g.toField ≤ C * ENNReal.ofReal (cubeLpNorm (originCube d 0) 2 u.toH1Function.toFun) := by
  let Q : TriadicCube d := originCube d 0
  let C₁ := ENNReal.ofReal
    (CubeDirichletWeakPoissonProblem.originCubeZeroTraceH1HilbertCoerciveConstant d 0)
  let C₂ := CubeDirichletWeakPoissonProblem.cubeDirichletH2RegularityConstantExact Q
  obtain ⟨K, hK, hfrac⟩ := exists_necas_unit_eseminorm_le_gradient d
  let C := C₁ + K * ENNReal.ofReal C₂ + 1
  refine ⟨C, zero_lt_one.trans_le (le_add_left le_rfl),
    ENNReal.add_lt_top.mpr ⟨ENNReal.add_lt_top.mpr
      ⟨ENNReal.ofReal_lt_top, ENNReal.mul_lt_top hK ENNReal.ofReal_lt_top⟩, ENNReal.one_lt_top⟩, ?_⟩
  intro u
  let f := u.toH1Function.toFun
  have hf : MemLp f 2 (normalizedCubeMeasure Q) := u.toH1Function.memL2_normalizedCubeMeasure
  obtain ⟨w, hw⟩ := exists_cube_dirichlet_poisson Q u.toH1Function.memL2
  obtain ⟨H, hH⟩ := (CubeDirichletWeakPoissonProblem.cubeDirichletH2RegularityExact Q).2 w f hf hw
  let G : CubeVectorH1Function Q := ⟨H.gradCoordH1Function⟩
  have hg : G.toField = w.toH1Function.grad := by rfl
  have hLp : MemLp (fun x => HilbertVec.ofVec (G.toField x)) 2 (normalizedCubeMeasure Q) := by
    rw [memLp_piLp_iff]
    exact fun i => (G.coord i).memL2_normalizedCubeMeasure
  have hSemi : cubeEuclideanWspESeminorm Q necasOrder FiniteLpExponent.two G.toField ≤
      K * ENNReal.ofReal C₂ * ENNReal.ofReal (cubeLpNorm Q 2 f) := by
    refine (hfrac G).trans ?_
    have h := unit_relative_gradient_eq_hessian H
    change G.relativeGradientCoordL2NormSum = H.hessianCoordL2NormSum at h
    rw [h, mul_assoc, ← ENNReal.ofReal_mul
      (CubeDirichletWeakPoissonProblem.cubeDirichletH2RegularityConstantExact_nonneg Q)]
    exact mul_le_mul_right (ENNReal.ofReal_le_ofReal hH) _
  let g : CubeEuclideanWspL2Field Q necasOrder FiniteLpExponent.two :=
    ⟨⟨⟨G.toField, hLp⟩, memCubeEuclideanWsp_of_memLp_of_eSeminorm_lt_top hLp
      (hSemi.trans_lt (ENNReal.mul_lt_top (ENNReal.mul_lt_top hK ENNReal.ofReal_lt_top)
        ENNReal.ofReal_lt_top))⟩, hLp⟩
  refine ⟨g, ?_, ?_⟩
  · change _ = ∫ x, vecDot (u.toH1Function.grad x) (G.toField x) ∂normalizedCubeMeasure Q
    rw [hg]
    exact unit_poisson_energy_pairing u w hw
  · change eLpNorm (fun x => HilbertVec.ofVec (G.toField x)) 2 (normalizedCubeMeasure Q) + _ ≤ _
    have hgrad := unit_poisson_gradient_norm_le u w hw
    rw [← hg] at hgrad
    calc
      _ ≤ C₁ * ENNReal.ofReal (cubeLpNorm Q 2 f) +
          K * ENNReal.ofReal C₂ * ENNReal.ofReal (cubeLpNorm Q 2 f) := add_le_add hgrad hSemi
      _ = (C₁ + K * ENNReal.ofReal C₂) * ENNReal.ofReal (cubeLpNorm Q 2 f) := by rw [add_mul]
      _ ≤ C * ENNReal.ofReal (cubeLpNorm Q 2 f) :=
        mul_le_mul_left le_self_add _

end

end SpontaneousStochasticity.FractionalNecas
