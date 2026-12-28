module

public import Algsuperdiff.StochasticProcess.Common.DivergenceForm.ScalarWeakSolution
public import Homogenization.Sobolev.H1.Definitions
import Algsuperdiff.StochasticProcess.Common.DivergenceForm.Decay.MaximumPrinciple
import Algsuperdiff.StochasticProcess.Common.DivergenceForm.ScalarWeakSolutionRestriction
import Algsuperdiff.Section4.Provider.Schauder.CubeSchauderFreezing
public import Algsuperdiff.Section5.Support.FieldDivergenceTest
import Homogenization.HighContrast.Coupled.Stampacchia.LevelEnergy

/-! # Weak comparison with smooth Poisson barriers -/

public section

namespace SpontaneousStochasticity.Localexit

open Homogenization MeasureTheory Filter
open DivergenceFormProcess.Form DivergenceFormProcess.Decay
open Algsuperdiff.Section5.Support
open scoped ENNReal

variable {d : ℕ} {U : Set (Vec d)}

/-- With nonpositive forcing, a subsolution with zero-trace positive part is nonpositive. -/
private theorem localexit_poisson_nonpos [NeZero d] (hU : IsOpenBoundedConvexDomain U)
    {u : H1Function U} {f : Vec d → ℝ}
    (hu : IsScalarForcedWeakSolution (fun _ => (1 : Mat d)) U f u)
    (hf : ∀ᵐ x ∂volume.restrict U, f x ≤ 0)
    (hp : MemH10 U (fun x => max (u.toFun x) 0)) :
    ∀ᵐ x ∂volume.restrict U, u.toFun x ≤ 0 := by
  have hp0 : MemH10 U (fun x => max (u.toFun x - 0) 0) := by simpa only [sub_zero] using hp
  let p := positivePartTest hp0
  have hpf := positivePartTest_toFun hp0
  have hpg := positivePartTest_grad_ae hU hp0
  have henergy : (∫ x in U, vecNormSq (p.toH1Function.grad x) ∂volume) =
      ∫ x in U, f x * p.toH1Function.toFun x ∂volume := by
    rw [← hu.2 p]
    apply integral_congr_ae
    filter_upwards [hpg] with x hx
    rw [matVecMul_one, hx, Set.indicator_apply]
    split_ifs
    · rfl
    · simp [vecNormSq, vecDot]
  have hInt : IntegrableOn (fun x => vecNormSq (p.toH1Function.grad x)) U :=
    integrableOn_vecDot_of_memVectorL2 p.toH1Function.grad_memVectorL2
      p.toH1Function.grad_memVectorL2
  have hz : (∫ x in U, vecNormSq (p.toH1Function.grad x)) = 0 := by
    apply le_antisymm _ (integral_nonneg (fun _ => vecNormSq_nonneg _))
    rw [henergy]
    apply integral_nonpos_of_ae
    filter_upwards [hf] with x hx
    rw [hpf]
    exact mul_nonpos_of_nonpos_of_nonneg hx (le_max_right _ _)
  have he := (integral_eq_zero_iff_of_nonneg (fun _ => vecNormSq_nonneg _) hInt).mp hz
  have hgzero : p.toH1Function.gradToVectorL2 = 0 := by
    apply Lp.ext
    filter_upwards [p.toH1Function.coeFn_gradToVectorL2, he,
      Lp.coeFn_zero (Vec d) 2 (volumeMeasureOn U)] with x hx hy hz
    rw [hx, hz]
    exact vecNormSq_eq_zero_iff.mp hy
  have hval := H10Function.toScalarL2_eq_zero_of_gradToVectorL2_eq_zero_of_exists_poincare_constant
    (H10Function.exists_poincare_constant_of_isOpenBoundedConvexDomain hU) p hgzero
  filter_upwards [p.toH1Function.coeFn_toScalarL2, Lp.coeFn_zero ℝ 2 (volumeMeasureOn U)] with x hx hz
  have heq : max (u.toFun x - 0) 0 = 0 := by
    rw [← congrFun hpf x, ← hx, hval]
    exact hz
  simpa only [sub_zero, max_eq_right_iff] using heq

/-- Comparison for identity coefficients with ordered forcing and a zero-trace positive difference. -/
theorem localexit_poisson_compare [NeZero d] (hU : IsOpenBoundedConvexDomain U)
    {u v : H1Function U} {f g : Vec d → ℝ}
    (hu : IsScalarForcedWeakSolution (fun _ => (1 : Mat d)) U f u)
    (hv : IsScalarForcedWeakSolution (fun _ => (1 : Mat d)) U g v)
    (hfg : ∀ x ∈ U, f x ≤ g x)
    (hp : MemH10 U (fun x => max (u.toFun x - v.toFun x) 0)) :
    ∀ᵐ x ∂volume.restrict U, u.toFun x ≤ v.toFun x := by
  have h := hu.sub (Algsuperdiff.Section4.Provider.Schauder.isEllipticFieldOn_one
    hU.isOpen.measurableSet) hv
  have hfg' := ae_restrict_of_forall_mem (μ := volume) hU.isOpen.measurableSet
    (fun x hx => sub_nonpos.mpr (hfg x hx))
  have hp' : MemH10 U (fun x => max ((u - v).toFun x) 0) := by
    simpa only [H1Function.sub_toFun, Pi.sub_apply] using hp
  simpa only [H1Function.sub_toFun, Pi.sub_apply, sub_nonpos] using
    localexit_poisson_nonpos hU h hfg' hp'

/-- A smooth function, viewed on a cube, solves the weak equation with the
negative divergence of its gradient. -/
theorem localexit_smooth_poisson (hU : IsOpenBoundedConvexDomain U)
    {u : Vec d → ℝ} (hu : ContDiff ℝ 2 u) :
    IsScalarForcedWeakSolution (fun _ => (1 : Mat d)) U
      (fun x => -vecFieldDiv (fun y i => fderiv ℝ u y (basisVec i)) x)
      (H1Function.ofContDiffOnIsOpenBoundedConvexDomain hU (hu.of_le (by norm_num))) := by
  let G : Vec d → Vec d := fun x i => fderiv ℝ u x (basisVec i)
  have hG (i : Fin d) : ContDiff ℝ 1 fun x => G x i :=
    (hu.fderiv_right (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).clm_apply contDiff_const
  have hcont : Continuous fun x => -vecFieldDiv G x := by
    apply Continuous.neg
    unfold vecFieldDiv
    exact continuous_finsetSum _ fun i _ =>
      ((hG i).continuous_fderiv (by simp)).clm_apply continuous_const
  refine ⟨memScalarL2_of_continuous_of_isBoundedDomain hU.isOpen.measurableSet
    hU.isBoundedDomain hcont, ?_⟩
  intro phi
  simp only [matVecMul_one, neg_mul, integral_neg]
  exact integral_vecDot_h10Grad_eq_neg_integral_vecFieldDiv_mul
    hU.isOpen.measurableSet hU.isBoundedDomain hG phi

end SpontaneousStochasticity.Localexit
