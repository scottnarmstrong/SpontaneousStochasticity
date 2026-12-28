module

public import SpontaneousStochasticity.Brown.Dirichlet
public import Algsuperdiff.Section4.Provider.ExcessDecay.OneStepWeylKernel
import Algsuperdiff.Section4.Provider.ExcessDecay.OneStepSchauderWeyl

/-!
# Interior mollification of the scalar Dirichlet equation

For a compact mollifier supported in the interior at the evaluation point,
the Laplacian of the mollified weak solution is the mollified load. This is
the inhomogeneous form of the weak harmonicity calculation.
-/

public section

namespace SpontaneousStochasticity.Brown

open Algsuperdiff.Section4.Provider.ExcessDecay.Schauder
open DivergenceFormProcess.Form Homogenization MeasureTheory Set
open scoped ENNReal Convolution

variable {d : ℕ} {U : Set (Vec d)}

/-- Coordinate integration by parts against a compact interior test. -/
theorem brownian_integral_weak_laplacian (u : H1Function U) {ψ : Vec d → ℝ}
    (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) (hc : HasCompactSupport ψ) (hs : tsupport ψ ⊆ U) :
    (∫ x in U, u x * euclideanCoordLaplacian ψ x) =
      -(∫ x in U, vecDot (u.grad x) (euclideanGradient ψ x)) := by
  have hpart (i : Fin d) :
      (∫ x in U, u x * euclideanCoordSecondDeriv i i ψ x) =
        -(∫ x in U, u.grad x i * euclideanCoordDeriv i ψ x) := by
    simpa only [euclideanCoordSecondDeriv, euclideanCoordDeriv] using
      u.hasWeakPartialDerivOn i (euclideanCoordDeriv i ψ)
        (contDiff_euclideanCoordDeriv hψ i)
        (hasCompactSupport_euclideanCoordDeriv hc i)
        ((tsupport_euclideanCoordDeriv_subset_tsupport i ψ).trans hs)
  have hL (i : Fin d) :
      Integrable (fun x => u x * euclideanCoordSecondDeriv i i ψ x) (volume.restrict U) := by
    have hm : MemLp (euclideanCoordSecondDeriv i i ψ) 2 (volume.restrict U) :=
      ((contDiff_euclideanCoordSecondDeriv hψ i i).continuous.memLp_of_hasCompactSupport
        (hasCompactSupport_euclideanCoordSecondDeriv hc i i)).restrict U
    exact u.memL2.integrable_mul hm
  have hR (i : Fin d) :
      Integrable (fun x => u.grad x i * euclideanCoordDeriv i ψ x) (volume.restrict U) := by
    have hm : MemLp (euclideanCoordDeriv i ψ) 2 (volume.restrict U) :=
      ((contDiff_euclideanCoordDeriv hψ i).continuous.memLp_of_hasCompactSupport
        (hasCompactSupport_euclideanCoordDeriv hc i)).restrict U
    exact (u.grad_memL2 i).integrable_mul hm
  simp only [euclideanCoordLaplacian, vecDot, Finset.mul_sum]
  change (∫ x in U, ∑ i : Fin d, u x * euclideanCoordSecondDeriv i i ψ x) =
    -(∫ x in U, ∑ i : Fin d, u.grad x i * euclideanCoordDeriv i ψ x)
  rw [integral_finsetSum _ (fun i _ => hL i), integral_finsetSum _ (fun i _ => hR i),
    ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun i _ => hpart i

/-- The coordinate Laplacian of the mollified scalar solution has the
mollified load wherever the translated kernel stays inside the domain. -/
theorem brownian_mollify_scalar_weak (hU : IsOpen U) {sigma : ℝ} {w : Vec d → ℝ}
    {u : H1Function U} (hu : IsScalarForcedWeakSolution (fun _ => sigma • (1 : Mat d)) U w u)
    {K : Vec d → ℝ} (hK : ContDiff ℝ (⊤ : ℕ∞) K) (hc : HasCompactSupport K)
    (x : Vec d) (hx : tsupport (fun y : Vec d => K (x - y)) ⊆ U) :
    sigma * euclideanCoordLaplacian
        (K ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] U.indicator u.toFun) x =
      - (K ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] U.indicator w) x := by
  let ψ : Vec d → ℝ := fun y => K (x - y)
  have hψ : ContDiff ℝ (⊤ : ℕ∞) ψ := hK.comp (contDiff_const.sub contDiff_id)
  have hψc : HasCompactSupport ψ := hc.comp_homeomorph (Homeomorph.subLeft x)
  have ht := hu.2 (H10Function.ofContDiff hU hψ hψc hx)
  change (∫ y in U, vecDot (matVecMul (sigma • (1 : Mat d)) (u.grad y)) (euclideanGradient ψ y)) =
    ∫ y in U, w y * ψ y at ht
  have hscale : ∀ y, vecDot (matVecMul (sigma • (1 : Mat d)) (u.grad y)) (euclideanGradient ψ y) =
      sigma * vecDot (u.grad y) (euclideanGradient ψ y) := by
    intro y
    have hid : matVecMul (1 : Mat d) (u.grad y) = u.grad y := Matrix.one_mulVec _
    rw [smul_matVecMul, hid, vecDot_smul_left]
  simp_rw [hscale, integral_const_mul] at ht
  have h₁ :
      euclideanCoordLaplacian
          (K ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] U.indicator u.toFun) x =
        ∫ y in U, u y * euclideanCoordLaplacian ψ y := by
    rw [euclideanCoordLaplacian_convolution_left hc hK (locallyIntegrable_indicator_h1 hU.measurableSet u),
      convolution_def]
    refine (integral_mul_indicator_const_sub_eq_setIntegral hU.measurableSet x
      (euclideanCoordLaplacian K) u.toFun).trans ?_
    apply setIntegral_congr_fun hU.measurableSet
    intro y _
    exact congrArg (u y * ·) (euclideanCoordLaplacian_comp_const_sub hK x y).symm
  have h₂ : (K ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] U.indicator w) x =
      ∫ y in U, w y * ψ y := by
    rw [convolution_def]
    exact integral_mul_indicator_const_sub_eq_setIntegral hU.measurableSet x K w
  rw [h₁, brownian_integral_weak_laplacian u hψ hψc hx, h₂, mul_neg, ht]

end SpontaneousStochasticity.Brown
