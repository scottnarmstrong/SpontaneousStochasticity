module

public import SpontaneousStochasticity.Statements.Defs.OpenCube
public import Algsuperdiff.StochasticProcess.Common.DivergenceForm.ScalarWeakSolution
public import Homogenization.Geometry.ConvexDomain
import SpontaneousStochasticity.Resolvent.Energy
import Algsuperdiff.StochasticProcess.Common.DivergenceForm.WholeSpace.ExitMeanValueIdentificationCarrier
import Homogenization.Sobolev.Foundations.AxisCube

/-!
# Killed weak equations on the zero-trace Sobolev carrier

Poincaré's inequality gives coercivity of the shifted form even at zero
discount. Realization of the value-gradient graph relates the solution class
to the pointwise weak equation used in the boundary estimates.
-/

public section

namespace SpontaneousStochasticity.Resolvent

open DivergenceFormProcess.Form Homogenization MeasureTheory
open ZeroTraceSobolev
open scoped RealInnerProductSpace

variable {d : ℕ} {Q : Set (Vec d)} {a : CoeffField d} {nu upper lam : ℝ}

theorem killed_openCube_domain (z : Vec d) (r : ℝ) :
    IsOpenBoundedConvexDomain (openCube z r) := by
  have heq : openCube z r = axisCube (fun i => z i - r / 2) r := by
    unfold openCube axisCube
    congr 1
    funext i
    congr 1
    ring
  rw [heq]
  exact isOpenBoundedConvexDomain_axisCube _ _

/-- Realize a Sobolev class by a zero-trace representative. -/
theorem killed_exists_h10_lift [NeZero d] (hQ : IsOpenBoundedConvexDomain Q)
    (u : ZeroTraceSobolev Q) : ∃ v : H10Function Q, ofH10Function v = u := by
  obtain ⟨v, hval, hgrad⟩ := exists_h10Function hQ u
  exact ⟨v, ZeroTraceSobolev.ext (by simpa only [toL2_ofH10Function] using hval)
    (by simpa only [gradient_ofH10Function] using hgrad)⟩

theorem killed_coefficientPairing_lifts (a : CoeffField d) (u v : H10Function Q) :
    coefficientPairing a Q (gradient (ofH10Function u)) (gradient (ofH10Function v)) =
      ∫ x in Q, vecDot (matVecMul (a x) (u.toH1Function.grad x)) (v.toH1Function.grad x) := by
  rw [gradient_ofH10Function, gradient_ofH10Function, coefficientPairing]
  apply integral_congr_ae
  filter_upwards
    [u.toH1Function.coeFn_gradToHilbertVectorL2, v.toH1Function.coeFn_gradToHilbertVectorL2,
      coeFn_hilbertVectorL2ToVectorL2 u.toH1Function.gradToHilbertVectorL2,
      coeFn_hilbertVectorL2ToVectorL2 v.toH1Function.gradToHilbertVectorL2] with x hu hv hu' hv'
  rw [hu', hv', hu, hv]
  rfl

/-- The two formulations agree for every representative. -/
theorem killed_weak_lift_iff [NeZero d] (hQ : IsOpenBoundedConvexDomain Q)
    (f : ScalarL2 Q) (u : H10Function Q) :
    IsAlphaShiftedWeakSolution a Q lam f (ofH10Function u) ↔
      IsScalarForcedWeakSolution a Q (fun x => f x - lam * u.toH1Function.toFun x)
        u.toH1Function := by
  refine ⟨isScalarForcedWeakSolution_sub_alpha_mul_of_isAlphaShiftedWeakSolution u, ?_⟩
  intro hu v
  obtain ⟨w, rfl⟩ := killed_exists_h10_lift hQ v
  rw [killed_coefficientPairing_lifts, toL2_ofH10Function, toL2_ofH10Function]
  exact killedWeak_shifted_test hu w

/-- Coercivity on a bounded domain, including at zero discount. -/
theorem killed_shiftedBilin_coercive [NeZero d]
    (hQ : IsOpenBoundedConvexDomain Q) (hnu : 0 < nu) (hlam : 0 ≤ lam)
    (hEll : IsEllipticFieldOn nu upper Q a) : IsCoercive (shiftedBilin hEll lam) := by
  obtain ⟨C, hC, hP⟩ := exists_poincare_constant hQ
  have hD : 0 < C ^ 2 + 1 := by positivity
  refine ⟨nu / (C ^ 2 + 1), div_pos hnu hD, fun u => ?_⟩
  have hnorm : ‖u‖ ^ 2 ≤ (C ^ 2 + 1) * ‖gradient u‖ ^ 2 := by
    have h := (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hC (norm_nonneg _))).2 (hP u)
    rw [norm_sq_eq, mul_pow] at *
    linarith only [h, show (C ^ 2 + 1) * ‖gradient u‖ ^ 2 =
      C ^ 2 * ‖gradient u‖ ^ 2 + ‖gradient u‖ ^ 2 by ring]
  calc
    nu / (C ^ 2 + 1) * ‖u‖ * ‖u‖ = nu / (C ^ 2 + 1) * ‖u‖ ^ 2 := by ring
    _ ≤ nu / (C ^ 2 + 1) * ((C ^ 2 + 1) * ‖gradient u‖ ^ 2) :=
      mul_le_mul_of_nonneg_left hnorm (div_nonneg hnu.le hD.le)
    _ = nu * ‖gradient u‖ ^ 2 := by rw [← mul_assoc, div_mul_cancel₀ _ hD.ne']
    _ ≤ coefficientPairing a Q (gradient u) (gradient u) :=
      mul_norm_gradient_sq_le_coefficientPairing hEll u
    _ ≤ shiftedBilin hEll lam u u := by
      rw [shiftedBilin_apply, real_inner_self_eq_norm_sq]
      exact le_add_of_nonneg_left (mul_nonneg hlam (sq_nonneg _))

/-- The bounded linear solution map for the scalar load and the divergence load. -/
noncomputable def killedLoadSolution [NeZero d] (hQ : IsOpenBoundedConvexDomain Q)
    (hnu : 0 < nu) (hlam : 0 ≤ lam) (hEll : IsEllipticFieldOn nu upper Q a) :
    (ScalarL2 Q × HilbertVectorL2 Q) →L[ℝ] ZeroTraceSobolev Q :=
  let B := killed_shiftedBilin_coercive hQ hnu hlam hEll
  B.continuousLinearEquivOfBilin.symm.toContinuousLinearMap.comp
    ((ContinuousLinearMap.adjoint (toL2 (U := Q))).comp (ContinuousLinearMap.fst ℝ _ _) -
      (ContinuousLinearMap.adjoint (gradient (U := Q))).comp (ContinuousLinearMap.snd ℝ _ _))

theorem killedLoadSolution_spec [NeZero d] (hQ : IsOpenBoundedConvexDomain Q)
    (hnu : 0 < nu) (hlam : 0 ≤ lam) (hEll : IsEllipticFieldOn nu upper Q a)
    (f : ScalarL2 Q) (G : HilbertVectorL2 Q) (u : ZeroTraceSobolev Q) :
    (∀ v : ZeroTraceSobolev Q, lam * inner ℝ (toL2 u) (toL2 v) +
      coefficientPairing a Q (gradient u) (gradient v) =
        inner ℝ f (toL2 v) - inner ℝ G (gradient v)) ↔
      u = killedLoadSolution hQ hnu hlam hEll (f, G) := by
  let B := killed_shiftedBilin_coercive hQ hnu hlam hEll
  let e := B.continuousLinearEquivOfBilin
  let rhs := ContinuousLinearMap.adjoint (toL2 (U := Q)) f -
    ContinuousLinearMap.adjoint (gradient (U := Q)) G
  have hrhs (v : ZeroTraceSobolev Q) :
      inner ℝ rhs v = inner ℝ f (toL2 v) - inner ℝ G (gradient v) := by
    rw [show rhs = _ from rfl, inner_sub_left,
      ContinuousLinearMap.adjoint_inner_left, ContinuousLinearMap.adjoint_inner_left]
  have hsol : killedLoadSolution hQ hnu hlam hEll (f, G) = e.symm rhs := rfl
  rw [hsol]
  constructor
  · intro hu
    apply e.injective
    rw [e.apply_symm_apply]
    symm
    apply B.unique_continuousLinearEquivOfBilin
    intro v
    rw [hrhs, ← hu v, shiftedBilin_apply]
  · rintro rfl v
    rw [← shiftedBilin_apply hEll, ← B.continuousLinearEquivOfBilin_apply,
      show B.continuousLinearEquivOfBilin (e.symm rhs) = rhs from e.apply_symm_apply _, hrhs]

/-- Existence and uniqueness of the weak solution with both loads. -/
theorem existsUnique_killedLoadSolution [NeZero d] (hQ : IsOpenBoundedConvexDomain Q)
    (hnu : 0 < nu) (hlam : 0 ≤ lam) (hEll : IsEllipticFieldOn nu upper Q a)
    (f : ScalarL2 Q) (G : HilbertVectorL2 Q) :
    ∃! u : ZeroTraceSobolev Q, ∀ v : ZeroTraceSobolev Q,
      lam * inner ℝ (toL2 u) (toL2 v) + coefficientPairing a Q (gradient u) (gradient v) =
        inner ℝ f (toL2 v) - inner ℝ G (gradient v) :=
  ⟨_, (killedLoadSolution_spec hQ hnu hlam hEll f G _).2 rfl,
    fun u hu => (killedLoadSolution_spec hQ hnu hlam hEll f G u).1 hu⟩

/-- Existence and uniqueness for the scalar resolvent at nonnegative discount. -/
theorem existsUnique_killedWeak [NeZero d] (hQ : IsOpenBoundedConvexDomain Q)
    (hnu : 0 < nu) (hlam : 0 ≤ lam) (hEll : IsEllipticFieldOn nu upper Q a)
    (f : ScalarL2 Q) : ∃! u : ZeroTraceSobolev Q, IsAlphaShiftedWeakSolution a Q lam f u := by
  simpa only [IsAlphaShiftedWeakSolution, inner_zero_left, sub_zero] using
    existsUnique_killedLoadSolution hQ hnu hlam hEll f 0

end SpontaneousStochasticity.Resolvent
