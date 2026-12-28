module

public import SpontaneousStochasticity.Twoform.Flux
public import SpontaneousStochasticity.Twoform.Adjoint
import SpontaneousStochasticity.Resolvent.Killed.SampleMeasurability
import SpontaneousStochasticity.Resolvent.Killed.Stream
import Algsuperdiff.StochasticProcess.Common.DivergenceForm.PartDomainTransport

/-! # The coupled Dirichlet equations from the forward and adjoint resolvents -/

public section

namespace SpontaneousStochasticity.Twoform

open DivergenceFormProcess.Form Homogenization MeasureTheory Resolvent TopologicalSpace
open ZeroTraceSobolev Interfaces.Occupation

variable {d : ℕ} {gamma : ℝ} {Q : Opens (Vec d)}

local notation "G" => HilbertVectorL2 (Q : Set (Vec d))

private theorem twoform_matVecMul_coeff (nu s : ℝ) (A : Mat d) (v : Vec d) :
    matVecMul (nu • (1 : Mat d) + s • A) v = nu • v + s • matVecMul A v := by
  rw [twoform_matVecMul_viscous]
  congr 1
  exact Matrix.smul_mulVec s A v

/-- The coefficient pairing is the viscosity inner product plus the signed
stream pairing. -/
theorem twoform_coefficient_pairing
    (hg : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32) (j : OmegaReg d gamma)
    (hQ : IsOpenBoundedConvexDomain (Q : Set (Vec d))) (nu s : ℝ) (F Z : G) :
    coefficientPairing (fun x => nu • (1 : Mat d) + s • anchoredStream hg j x)
      (Q : Set (Vec d)) F Z =
    nu * inner ℝ F Z + s * inner ℝ (twoform_streamMultiplier hg j hQ F) Z := by
  let K := twoform_streamMultiplier hg j hQ
  rw [← real_inner_smul_left, ← real_inner_smul_left, ← inner_add_left,
    coefficientPairing_eq_integral_inner, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_add (nu • F) (s • K F), Lp.coeFn_smul nu F, Lp.coeFn_smul s (K F),
    twoform_streamMultiplier_ae hg j hQ F] with x hadd hnu hs hK
  change inner ℝ (HilbertVec.applyMat _ (F x)) (Z x) = inner ℝ ((nu • F + s • K F) x) (Z x)
  rw [hadd, Pi.add_apply, hnu, hs, Pi.smul_apply, Pi.smul_apply, hK]
  congr 1
  apply (HilbertVec.continuousLinearEquivVec d).injective
  change matVecMul (nu • (1 : Mat d) + s • anchoredStream hg j x) (HilbertVec.toVec (F x)) =
    nu • HilbertVec.toVec (F x) + s • matVecMul (anchoredStream hg j x) (HilbertVec.toVec (F x))
  exact twoform_matVecMul_coeff nu s _ _

/-- Antisymmetry of the anchored stream on the vector (L^2) carrier. -/
theorem twoform_stream_skew
    (hg : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32) (j : OmegaReg d gamma)
    (hQ : IsOpenBoundedConvexDomain (Q : Set (Vec d))) (F Z : G) :
    inner ℝ (twoform_streamMultiplier hg j hQ F) Z =
      - inner ℝ (twoform_streamMultiplier hg j hQ Z) F := by
  rw [L2.inner_def, L2.inner_def, ← integral_neg]
  apply integral_congr_ae
  filter_upwards [twoform_streamMultiplier_ae hg j hQ F, twoform_streamMultiplier_ae hg j hQ Z]
    with x hF hZ
  change inner ℝ ((twoform_streamMultiplier hg j hQ F) x) (Z x) =
    -inner ℝ ((twoform_streamMultiplier hg j hQ Z) x) (F x)
  rw [hF, hZ, HilbertVec.inner_def, HilbertVec.inner_def]
  change vecDot (matVecMul (anchoredStream hg j x) (HilbertVec.toVec (F x))) (HilbertVec.toVec (Z x)) =
    -vecDot (matVecMul (anchoredStream hg j x) (HilbertVec.toVec (Z x))) (HilbertVec.toVec (F x))
  rw [← vecDot_matVecMul_transpose, killed_anchoredStream_skew hg j]
  change vecDot (HilbertVec.toVec (F x)) (Matrix.mulVec (-anchoredStream hg j x) (HilbertVec.toVec (Z x))) = _
  rw [Matrix.neg_mulVec, vecDot_neg_right, vecDot_comm]
  rfl

/-- The mixed flux pairing equals the coordinate integral used in the two
Euler equations. -/
theorem twoform_mixed_pairing
    (hg : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32) (j : OmegaReg d gamma)
    (hQ : IsOpenBoundedConvexDomain (Q : Set (Vec d))) (nu : ℝ)
    (v h w : H10Function (Q : Set (Vec d))) :
    inner ℝ (nu • gradient (ofH10Function v) +
      twoform_streamMultiplier hg j hQ (gradient (ofH10Function h)))
        (gradient (ofH10Function w)) =
      ∫ x in (Q : Set (Vec d)), vecDot
        (nu • v.toH1Function.grad x + matVecMul (anchoredStream hg j x) (h.toH1Function.grad x))
          (w.toH1Function.grad x) := by
  let A := gradient (ofH10Function v)
  let B := gradient (ofH10Function h)
  let K := twoform_streamMultiplier hg j hQ
  rw [twoform_inner_gradient]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_add (nu • A) (K B), Lp.coeFn_smul nu A, twoform_streamMultiplier_ae hg j hQ B,
    v.toH1Function.coeFn_gradToHilbertVectorL2, h.toH1Function.coeFn_gradToHilbertVectorL2]
    with x hadd hnu hK hv hh
  have ha : A x = WithLp.toLp 2 (v.toH1Function.grad x) := by
    rw [show A = gradient (ofH10Function v) from rfl, gradient_ofH10Function]
    exact hv
  have hb : B x = WithLp.toLp 2 (h.toH1Function.grad x) := by
    rw [show B = gradient (ofH10Function h) from rfl, gradient_ofH10Function]
    exact hh
  change vecDot (fun i => (nu • A + K B) x i) _ = _
  rw [hadd, Pi.add_apply, hnu, Pi.smul_apply, hK, ha, hb]
  rfl

end SpontaneousStochasticity.Twoform
