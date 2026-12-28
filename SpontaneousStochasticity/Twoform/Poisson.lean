module

public import SpontaneousStochasticity.Twoform.Flux
public import SpontaneousStochasticity.Interfaces.Oplimit
public import SpontaneousStochasticity.Statements.Defs.CurrentEnergy
public import SpontaneousStochasticity.Statements.Defs.DirichletTrial
public import Mathlib.Analysis.InnerProductSpace.Positive
public import Mathlib.Data.EReal.Basic
public import Mathlib.Topology.Semicontinuity.Basic
public import Homogenization.Sobolev.H1.Algebra.H10Function
import Homogenization.Deterministic.ConstantCoefficientDirichletBesov.PublicTheorems
import Algsuperdiff.StochasticProcess.Common.DivergenceForm.PartDomainTransport

/-! # The Poisson residual and the least-energy current -/

public section

namespace SpontaneousStochasticity.Twoform

open DivergenceFormProcess.Form Homogenization MeasureTheory Resolvent TopologicalSpace
open ZeroTraceSobolev
open scoped ENNReal

variable {d : ℕ} [NeZero d] {gamma : ℝ} {Q : Opens (Vec d)}

local notation "V" => ZeroTraceSobolev (Q : Set (Vec d))
local notation "H" => ScalarL2 (Q : Set (Vec d))
local notation "G" => HilbertVectorL2 (Q : Set (Vec d))

/-- The two-load form domain with its unweighted product Sobolev norm. -/
abbrev TwoformDomain {d : ℕ} (Q : Set (Vec d)) :=
  WithLp 2 (ZeroTraceSobolev Q × ScalarL2 Q)

/-- The zero-discount Dirichlet Poisson solution, applied to the scaled
second load and the divergence of the stream flux. -/
noncomputable def twoform_poisson (hQ : IsOpenBoundedConvexDomain (Q : Set (Vec d)))
    (K : G →L[ℝ] G) (lam : ℝ) : TwoformDomain (Q : Set (Vec d)) →L[ℝ] V :=
  (killedLoadSolution hQ one_pos le_rfl (isEllipticFieldOn_identityCoeffField Q.isOpen.measurableSet)).comp
    ((lam • WithLp.sndL 2 ℝ V H).prod ((K.comp gradient).comp (WithLp.fstL 2 ℝ V H)))

omit [NeZero d] in
private theorem twoform_identity_pairing (F Z : G) :
    coefficientPairing (identityCoeffField d) (Q : Set (Vec d)) F Z = inner ℝ F Z := by
  rw [coefficientPairing_eq_integral_inner, L2.inner_def]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun x => by
    apply congrArg (fun y : HilbertVec d => inner ℝ y (Z x))
    change HilbertVec.ofVec (matVecMul (identityCoeffField d x) (HilbertVec.toVec (F x))) = F x
    rw [matVecMul_identityCoeffField, HilbertVec.ofVec_toVec]

/-- Characterization of the Poisson solution by testing in the graph space. -/
theorem twoform_poisson_spec (hQ : IsOpenBoundedConvexDomain (Q : Set (Vec d)))
    (K : G →L[ℝ] G) (lam : ℝ) (p : TwoformDomain (Q : Set (Vec d))) (w : V) :
    inner ℝ (gradient (twoform_poisson hQ K lam p)) (gradient w) =
      inner ℝ (lam • p.snd) (toL2 w) - inner ℝ (K (gradient p.fst)) (gradient w) := by
  have hw := (killedLoadSolution_spec hQ one_pos le_rfl
    (isEllipticFieldOn_identityCoeffField Q.isOpen.measurableSet)
    (lam • p.snd) (K (gradient p.fst)) _).2 rfl w
  simp only [twoform_poisson, ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
    smul_apply, WithLp.sndL_apply, WithLp.fstL_apply]
  simpa only [twoform_identity_pairing, zero_mul, zero_add] using hw

/-- The current with Poisson residual satisfies the required weak divergence. -/
theorem twoform_poisson_test (hQ : IsOpenBoundedConvexDomain (Q : Set (Vec d)))
    (K : G →L[ℝ] G) (lam : ℝ) (p : TwoformDomain (Q : Set (Vec d))) (w : V) :
    inner ℝ (K (gradient p.fst) + gradient (twoform_poisson hQ K lam p)) (gradient w) =
      inner ℝ (lam • p.snd) (toL2 w) := by
  rw [inner_add_left, twoform_poisson_spec, add_sub_cancel]

omit [NeZero d] in
/-- The vector field making up the residual on the energy carrier. -/
theorem twoform_residual_ae
    (hg : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32) (j : OmegaReg d gamma)
    (hQ : IsOpenBoundedConvexDomain (Q : Set (Vec d)))
    (v : H10Function (Q : Set (Vec d))) (current : CurrentWithDivergence Q) :
    currentResidual hg j v.toH1Function current =ᵐ[volume.restrict (Q : Set (Vec d))]
      (current.1.1 - twoform_streamMultiplier hg j hQ (gradient (ofH10Function v)) : G) := by
  let F := gradient (ofH10Function v)
  let K := twoform_streamMultiplier hg j hQ
  filter_upwards [Lp.coeFn_sub current.1.1 (K F), twoform_streamMultiplier_ae hg j hQ F,
    v.toH1Function.coeFn_gradToHilbertVectorL2] with x hsub hk hv
  have hF : F x = WithLp.toLp 2 (v.toH1Function.grad x) := by
    rw [show F = gradient (ofH10Function v) from rfl, gradient_ofH10Function]
    exact hv
  rw [hsub, Pi.sub_apply, hk, hF]
  rfl

omit [NeZero d] in
/-- The trial energy is finite and equals the real sum of squares in the
unnormalized Hilbert norms. -/
theorem twoform_currentEnergy_eq
    (hg : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32) (j : OmegaReg d gamma)
    (hQ : IsOpenBoundedConvexDomain (Q : Set (Vec d))) (nu : {r : ℝ // 0 < r})
    (v : H10Function (Q : Set (Vec d))) (current : CurrentWithDivergence Q) :
    currentEnergy hg j nu v.toH1Function current =
      ENNReal.ofReal (nu.val * ‖gradient (ofH10Function v)‖ ^ 2 +
        nu.val⁻¹ * ‖current.1.1 - twoform_streamMultiplier hg j hQ
          (gradient (ofH10Function v))‖ ^ 2) := by
  have hgrad : (fun x => WithLp.toLp 2 (v.toH1Function.grad x)) =ᵐ[volume.restrict (Q : Set (Vec d))]
      (gradient (ofH10Function v) : G) := by
    rw [gradient_ofH10Function]
    exact v.toH1Function.coeFn_gradToHilbertVectorL2.symm
  rw [currentEnergy, eLpNorm_congr_ae hgrad, eLpNorm_congr_ae (twoform_residual_ae hg j hQ v current),
    ← Lp.enorm_def, ← Lp.enorm_def, ← ofReal_norm, ← ofReal_norm,
    ENNReal.ofReal_add (mul_nonneg nu.property.le (sq_nonneg _))
      (mul_nonneg (inv_nonneg.mpr nu.property.le) (sq_nonneg _)),
    ENNReal.ofReal_mul nu.property.le, ENNReal.ofReal_mul (inv_nonneg.mpr nu.property.le),
    ENNReal.ofReal_pow (norm_nonneg _), ENNReal.ofReal_pow (norm_nonneg _),
    ENNReal.ofReal_inv_of_pos nu.property]

end SpontaneousStochasticity.Twoform
