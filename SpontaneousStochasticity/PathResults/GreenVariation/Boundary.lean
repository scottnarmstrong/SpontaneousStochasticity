module

public import SpontaneousStochasticity.PathResults.Interfaces.Response
import SpontaneousStochasticity.Sharp.Elliptic.Variation
import SpontaneousStochasticity.Trace.ZeroBoundary
import SpontaneousStochasticity.Viscous.Exist.Representative
import Homogenization.Deterministic.ConstantCoefficientDirichletBesov.Basic
import Algsuperdiff.Section4.Provider.Schauder.CubeSchauderExistence
import Homogenization.Book.Ch03.Theorems.PublicInternalBridges.H1Transport

/-! # Smooth Dirichlet tests and the skew drift pairing on a cube -/

public section

namespace SpontaneousStochasticity.PathResults.GreenVariation

open Homogenization Homogenization.Book.Ch02 MeasureTheory Set Viscous Sharp Sharp.Elliptic
open Algsuperdiff.Section4.Support DivergenceFormProcess.Form
open scoped ENNReal Matrix.Norms.Elementwise

variable {d : ℕ}

open Algsuperdiff.Section4.Provider.Schauder Algsuperdiff.Section5.Support
open Algsuperdiff.Frozen.Assumptions

/-- A real component of a normalized Dirichlet wave. -/
structure Test (Q : Set (Vec d)) (f : Vec d → ℝ) : Prop where
  smooth : ContDiff ℝ (⊤ : ℕ∞) f
  boundary : ∀ x ∈ closure Q, x ∉ Q → f x = 0
  value : ∀ x ∈ Q, |f x| ≤ 1
  deriv : ∀ x ∈ Q, ∀ b, |fderiv ℝ f x b| ≤ ‖b‖
  laplace : ∀ x ∈ Q, |euclideanCoordLaplacian f x| ≤ 1

variable {r : ℝ} {f g : Vec d → ℝ}

/-- The smooth gradient itself may be used in the Sobolev test. -/
theorem Test.lift (hr : 0 < r) (hf : Test (openCube 0 r) f) :
    ∃ u : H10Function (openCube 0 r),
      u.toH1Function.toFun = f ∧ u.toH1Function.grad = euclideanGradient f := by
  have hQ := viscousCube_domain (0 : Vec d) r
  let v := H1Function.ofContDiffOnIsOpenBoundedConvexDomain hQ
    (hf.smooth.of_le (by simp))
  obtain ⟨u, hu⟩ := Trace.memH10_trace_of_continuous_zero_boundary hr v
    hf.smooth.continuous.continuousOn hf.boundary .rfl
  have he : u.toH1Function.toFun = v.toFun := hu
  have hg := Homogenization.Book.Ch03.H1Function.grad_ae_eq_of_toFun_ae_eq
    hQ.isOpen (u := u.toH1Function) (v := v) (Filter.Eventually.of_forall (congrFun he))
  let w : H10Function (openCube 0 r) :=
    { u with
      toH1Function := v
      tendsto_approx := by rw [← he]; exact u.tendsto_approx
      tendsto_approx_grad := fun i => (u.tendsto_approx_grad i).congr fun n =>
        eLpNorm_congr_ae (hg.mono fun x hx => by rw [hx]) }
  exact ⟨w, rfl, rfl⟩

/-- Integration by parts with a zero-trace potential allows the smooth
factor to reach the faces. -/
theorem weak_lap {Q : Set (Vec d)} (hQ : IsOpenBoundedConvexDomain Q)
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (u : H10Function Q) :
    (∫ x in Q, vecDot (euclideanGradient f x) (u.toH1Function.grad x)) =
      -(∫ x in Q, euclideanCoordLaplacian f x * u.toH1Function.toFun x) := by
  let v (i : Fin d) := H1Function.ofContDiffOnIsOpenBoundedConvexDomain hQ
    ((contDiff_euclideanCoordDeriv hf i).of_le (by simp))
  change (∫ x in Q, ∑ i, (v i) x * u.toH1Function.grad x i) =
    -(∫ x in Q, (∑ i, (v i).grad x i) * u.toH1Function.toFun x)
  simp_rw [Finset.sum_mul]
  have hL (i : Fin d) : IntegrableOn (fun x => (v i) x * u.toH1Function.grad x i) Q :=
    (v i).memL2.integrable_mul (u.toH1Function.grad_memL2 i)
  have hR (i : Fin d) : IntegrableOn (fun x => (v i).grad x i * u.toH1Function.toFun x) Q :=
    ((v i).grad_memL2 i).integrable_mul u.toH1Function.memL2
  rw [integral_finsetSum _ (fun i _ => hL i), integral_finsetSum _ (fun i _ => hR i),
    ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun i _ =>
    H1Function.integral_mul_zeroTrace_gradCoord_eq_neg_integral_gradCoord_mul (v i) u i

theorem directional (f : Vec d → ℝ) (x v : Vec d) :
    fderiv ℝ f x v = vecDot v (euclideanGradient f x) := by
  have he : v = ∑ i : Fin d, v i • basisVec i := by
    funext j
    simp [basisVec, Finset.sum_apply, Pi.single_apply, mul_ite]
  conv_lhs => rw [he]
  simp only [map_sum, map_smul, smul_eq_mul]
  rfl

private theorem skew_shell (j : ShellField d) (x : Vec d) : matTranspose (j x) = -j x := by
  ext i k
  exact j.2.2.2 x k i

/-- Moving the velocity derivative to the other Dirichlet test reverses its sign. -/
theorem drift_skew (j : ShellSequence d) (hr : 0 < r)
    (hf : Test (openCube 0 r) f) (hg : Test (openCube 0 r) g) :
    (∫ x in openCube 0 r, f x * fderiv ℝ g x (drift j x)) =
      -(∫ x in openCube 0 r, g x * fderiv ℝ f x (drift j x)) := by
  obtain ⟨V, hv, hv'⟩ := hf.lift hr
  obtain ⟨W, hw, hw'⟩ := hg.lift hr
  have hQ := viscousCube_domain (0 : Vec d) r
  have h₁ := integral_vecDot_smul_matFieldDiv_eq_integral_vecDot_matVecMul hQ
    (contDiff_one_shellField_entry (j 0)) (skew_shell (j 0)) V.toH1Function W
  have h₂ := integral_vecDot_smul_matFieldDiv_eq_integral_vecDot_matVecMul hQ
    (contDiff_one_shellField_entry (j 0)) (skew_shell (j 0)) W.toH1Function V
  simp only [drift_eq_matFieldDiv, vecDot_smul_left, hv, hv', hw, hw'] at h₁ h₂
  simp_rw [directional]
  rw [h₁, h₂, ← integral_neg]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun x => by
    dsimp only
    rw [vecDot_comm (matVecMul (j 0 x) _), ← vecDot_matVecMul_transpose,
      skew_shell, neg_matVecMul, vecDot_neg_right, neg_neg]

end SpontaneousStochasticity.PathResults.GreenVariation
