module

public import SpontaneousStochasticity.Interfaces.Oplimit
public import SpontaneousStochasticity.Statements.Defs.CurrentEnergy
public import SpontaneousStochasticity.Statements.Defs.DirichletTrial
public import Mathlib.Analysis.InnerProductSpace.Positive
public import Mathlib.Data.EReal.Basic
public import Mathlib.Topology.Semicontinuity.Basic
public import Homogenization.Sobolev.H1.Algebra.H10Function
public import SpontaneousStochasticity.Resolvent.Killed.Variational
import SpontaneousStochasticity.Cellpair.CurrentPairing
import SpontaneousStochasticity.Resolvent.Killed.Resolvent
import SpontaneousStochasticity.Resolvent.Killed.Stream
import SpontaneousStochasticity.Resolvent.Energy

/-! # The stream multiplier and the weak divergence on the Hilbert carriers -/

public section

namespace SpontaneousStochasticity.Twoform

open DivergenceFormProcess.Form Homogenization MeasureTheory Resolvent TopologicalSpace
open ZeroTraceSobolev
open scoped Distributions ENNReal

variable {d : ℕ} {gamma : ℝ} {Q : Opens (Vec d)}

theorem twoform_matVecMul_viscous (t : ℝ) (A : Mat d) (v : Vec d) :
    matVecMul (t • (1 : Mat d) + A) v = t • v + matVecMul A v := by
  classical
  change Matrix.mulVec (t • (1 : Mat d) + A) v = t • v + Matrix.mulVec A v
  rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]

/-- The (L^2) multiplier by the anchored stream, obtained by subtracting
the identity from the elliptic multiplier for (I+\widetilde k). -/
noncomputable def twoform_streamMultiplier
    (hg : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32) (j : OmegaReg d gamma)
    (hQ : IsOpenBoundedConvexDomain (Q : Set (Vec d))) :
    HilbertVectorL2 (Q : Set (Vec d)) →L[ℝ] HilbertVectorL2 (Q : Set (Vec d)) :=
  let hc := killed_exists_viscous_ellipticity hQ one_pos (killed_anchoredStream_skew hg j)
    (killed_anchoredStream_continuous hg j).continuousOn
  hilbertCoeffOperator (Classical.choose_spec hc) - ContinuousLinearMap.id ℝ _

theorem twoform_streamMultiplier_ae
    (hg : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32) (j : OmegaReg d gamma)
    (hQ : IsOpenBoundedConvexDomain (Q : Set (Vec d))) (F : HilbertVectorL2 (Q : Set (Vec d))) :
    twoform_streamMultiplier hg j hQ F =ᵐ[volume.restrict (Q : Set (Vec d))]
      fun x => HilbertVec.applyMat (anchoredStream hg j x) (F x) := by
  let hc := killed_exists_viscous_ellipticity hQ one_pos (killed_anchoredStream_skew hg j)
    (killed_anchoredStream_continuous hg j).continuousOn
  let T := hilbertCoeffOperator (Classical.choose_spec hc)
  change T F - F =ᵐ[volume.restrict (Q : Set (Vec d))] _
  filter_upwards [Lp.coeFn_sub (T F) F, ae_hilbertCoeffOperator_apply (Classical.choose_spec hc) F]
    with x hsub hx
  change (T F - F) x = _ at hsub
  change (T F) x = _ at hx
  rw [hsub, Pi.sub_apply, hx]
  apply (HilbertVec.continuousLinearEquivVec d).injective
  change matVecMul ((1 : ℝ) • (1 : Mat d) + anchoredStream hg j x) (HilbertVec.toVec (F x)) -
      HilbertVec.toVec (F x) = _
  rw [twoform_matVecMul_viscous, one_smul, add_sub_cancel_left]
  rfl

/-- The vector (L^2) inner product against the gradient of a representative
is the unnormalized integral of the coordinate pairing. -/
theorem twoform_inner_gradient (F : HilbertVectorL2 (Q : Set (Vec d)))
    (v : H10Function (Q : Set (Vec d))) :
    inner ℝ F (gradient (ofH10Function v)) =
      ∫ x in (Q : Set (Vec d)), vecDot (fun i => F x i) (v.toH1Function.grad x) := by
  rw [gradient_ofH10Function, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [v.toH1Function.coeFn_gradToHilbertVectorL2] with x hx
  change inner ℝ (F x) (v.toH1Function.gradToHilbertVectorL2 x) = _
  rw [hx, HilbertVec.inner_def]
  rfl

/-- The scalar (L^2) inner product with a Sobolev representative. -/
theorem twoform_inner_value (z : ScalarL2 (Q : Set (Vec d))) (v : H10Function (Q : Set (Vec d))) :
    inner ℝ z (toL2 (ofH10Function v)) =
      ∫ x in (Q : Set (Vec d)), z x * v.toH1Function.toFun x := by
  rw [toL2_ofH10Function]
  exact (killedWeak_scalar_pairing z v.toH1Function).symm

/-- The distributional divergence of a current pairs with all zero-trace
Sobolev tests. -/
theorem twoform_current_pairing (current : CurrentWithDivergence Q)
    (v : H10Function (Q : Set (Vec d))) :
    inner ℝ current.1.1 (gradient (ofH10Function v)) =
      inner ℝ current.1.2 (toL2 (ofH10Function v)) := by
  rw [twoform_inner_gradient, twoform_inner_value]
  exact Cellpair.integral_cellpair_current_test current v

/-- Testing on the zero-trace Sobolev carrier is sufficient to construct
a current with the prescribed distributional divergence. -/
@[expose] def twoform_mkCurrent (J : HilbertVectorL2 (Q : Set (Vec d))) (z : ScalarL2 (Q : Set (Vec d)))
    (h : ∀ w : ZeroTraceSobolev (Q : Set (Vec d)), inner ℝ J (gradient w) = inner ℝ z (toL2 w)) :
    CurrentWithDivergence Q :=
  ⟨(J, z), fun phi => by
    let w := H10Function.ofContDiff Q.isOpen phi.contDiff phi.hasCompactSupport phi.tsupport_subset
    have hw := h (ofH10Function w)
    rwa [twoform_inner_gradient, twoform_inner_value] at hw⟩

@[simp] theorem twoform_mkCurrent_val (J : HilbertVectorL2 (Q : Set (Vec d)))
    (z : ScalarL2 (Q : Set (Vec d)))
    (h : ∀ w : ZeroTraceSobolev (Q : Set (Vec d)), inner ℝ J (gradient w) = inner ℝ z (toL2 w)) :
    (twoform_mkCurrent J z h).1 = (J, z) := rfl

/-- Pairing the stream multiplier with a weak gradient recovers the source's
skew coefficient integral. -/
theorem twoform_stream_pairing
    (hg : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32) (j : OmegaReg d gamma)
    (hQ : IsOpenBoundedConvexDomain (Q : Set (Vec d))) (v w : H10Function (Q : Set (Vec d))) :
    inner ℝ (twoform_streamMultiplier hg j hQ (gradient (ofH10Function v)))
        (gradient (ofH10Function w)) =
      ∫ x in (Q : Set (Vec d)), vecDot
        (matVecMul (anchoredStream hg j x) (v.toH1Function.grad x)) (w.toH1Function.grad x) := by
  rw [twoform_inner_gradient, gradient_ofH10Function]
  apply integral_congr_ae
  filter_upwards [twoform_streamMultiplier_ae hg j hQ v.toH1Function.gradToHilbertVectorL2,
    v.toH1Function.coeFn_gradToHilbertVectorL2] with x hF hv
  change (twoform_streamMultiplier hg j hQ v.toH1Function.gradToHilbertVectorL2) x = _ at hF
  rw [hF, hv]
  rfl

end SpontaneousStochasticity.Twoform
