module

public import SpontaneousStochasticity.Resolvent.Killed.Resolvent
import SpontaneousStochasticity.Resolvent.MaxPrinciple
import Homogenization.Sobolev.PotentialSolenoidalL2
import Homogenization.CoarseGraining.ThetaEllipticity

/-!
# Operator identities and bounds for killed resolvents

The adjoint reverses the skew coefficient. Comparing the resulting weak
equations at two viscosities gives the viscosity identity.
-/

public section

namespace SpontaneousStochasticity.Resolvent

open DivergenceFormProcess.Form Homogenization MeasureTheory
open ZeroTraceSobolev
open scoped ENNReal RealInnerProductSpace

variable {d : ℕ} [NeZero d] {Q : Set (Vec d)} {a k : CoeffField d}
variable {nu mu lam A B : ℝ}

/-- The killed resolvent acting on the scalar Hilbert space. -/
@[expose] noncomputable def killedResolventL2 (hQ : IsOpenBoundedConvexDomain Q)
    (hnu : 0 < nu) (hlam : 0 ≤ lam) (hEll : IsEllipticFieldOn nu A Q a) :
    ScalarL2 Q →L[ℝ] ScalarL2 Q :=
  toL2.comp (killedResolventLinear hQ hnu hlam hEll)

theorem killedResolventLinear_exists_lift (hQ : IsOpenBoundedConvexDomain Q)
    (hnu : 0 < nu) (hlam : 0 ≤ lam) (hEll : IsEllipticFieldOn nu A Q a) (f : ScalarL2 Q) :
    ∃ u : H10Function Q, ofH10Function u = killedResolventLinear hQ hnu hlam hEll f ∧
      IsScalarForcedWeakSolution a Q (fun x => f x - lam * u.toH1Function.toFun x)
        u.toH1Function := by
  obtain ⟨u, hu⟩ := killed_exists_h10_lift hQ (killedResolventLinear hQ hnu hlam hEll f)
  exact ⟨u, hu, (killed_weak_lift_iff hQ f u).1
    ((killedResolventLinear_weak_iff hQ hnu hlam hEll f _).2 hu)⟩

/-- Transposition of the scalar resolvent is reversal of the skew field. -/
theorem killedResolventL2_adjoint (hQ : IsOpenBoundedConvexDomain Q)
    (hnu : 0 < nu) (hlam : 0 ≤ lam)
    (hk : ∀ᵐ x ∂volume.restrict Q, matTranspose (k x) = -k x)
    (hEll : IsEllipticFieldOn nu A Q (fun x => nu • (1 : Mat d) + k x))
    (hEllT : IsEllipticFieldOn nu B Q (fun x => nu • (1 : Mat d) - k x)) :
    ContinuousLinearMap.adjoint (killedResolventL2 hQ hnu hlam hEll) =
      killedResolventL2 hQ hnu hlam hEllT := by
  ext g : 1
  apply ext_inner_right ℝ
  intro f
  rw [ContinuousLinearMap.adjoint_inner_left]
  obtain ⟨u, hu, hw⟩ := killedResolventLinear_exists_lift hQ hnu hlam hEll f
  obtain ⟨v, hv, hwt⟩ := killedResolventLinear_exists_lift hQ hnu hlam hEllT g
  change inner ℝ g (toL2 (killedResolventLinear hQ hnu hlam hEll f)) =
    inner ℝ (toL2 (killedResolventLinear hQ hnu hlam hEllT g)) f
  rw [← hu, ← hv, toL2_ofH10Function, toL2_ofH10Function, real_inner_comm f v.toH1Function.toScalarL2]
  exact (killedWeak_adjoint_pairing hk f g u v hw hwt).symm

/-- The two energy bounds for the source, with explicit constants. -/
theorem killedResolventL2_energy (hQ : IsOpenBoundedConvexDomain Q)
    (hnu : 0 < nu) (hlam : 0 < lam)
    (hk : ∀ᵐ x ∂volume.restrict Q, matTranspose (k x) = -k x)
    (hEll : IsEllipticFieldOn nu A Q (fun x => nu • (1 : Mat d) + k x))
    (f : ScalarL2 Q) :
    ‖killedResolventL2 hQ hnu hlam.le hEll f‖ ≤ lam⁻¹ * ‖f‖ ∧
      nu * ‖gradient (killedResolventLinear hQ hnu hlam.le hEll f)‖ ^ 2 ≤
        (4 * lam)⁻¹ * ‖f‖ ^ 2 := by
  obtain ⟨u, hu, hw⟩ := killedResolventLinear_exists_lift hQ hnu hlam.le hEll f
  simpa only [killedResolventL2, ContinuousLinearMap.comp_apply, ← hu,
    toL2_ofH10Function, gradient_ofH10Function] using killedWeak_l2_bounds hnu hlam hk f u hw

/-- The operator norm version of the scalar contraction bound. -/
theorem killedResolventL2_opNorm (hQ : IsOpenBoundedConvexDomain Q)
    (hnu : 0 < nu) (hlam : 0 < lam)
    (hk : ∀ᵐ x ∂volume.restrict Q, matTranspose (k x) = -k x)
    (hEll : IsEllipticFieldOn nu A Q (fun x => nu • (1 : Mat d) + k x)) :
    ‖killedResolventL2 hQ hnu hlam.le hEll‖ ≤ lam⁻¹ :=
  ContinuousLinearMap.opNorm_le_bound _ (inv_nonneg.mpr hlam.le)
    fun f => (killedResolventL2_energy hQ hnu hlam hk hEll f).1

/-- Essential-supremum contraction of the killed resolvent at positive discount. -/
theorem killedResolventL2_linf (hQ : IsOpenBoundedConvexDomain Q)
    (hnu : 0 < nu) (hlam : 0 < lam)
    (hk : ∀ᵐ x ∂volume.restrict Q, matTranspose (k x) = -k x)
    (hEll : IsEllipticFieldOn nu A Q (fun x => nu • (1 : Mat d) + k x))
    (f : ScalarL2 Q) (hf : MemLp f ∞ (volume.restrict Q)) :
    let u := killedResolventL2 hQ hnu hlam.le hEll f
    MemLp u ∞ (volume.restrict Q) ∧
      (eLpNorm u ∞ (volume.restrict Q)).toReal ≤
        lam⁻¹ * (eLpNorm f ∞ (volume.restrict Q)).toReal := by
  obtain ⟨u, hu, hw⟩ := killedResolventLinear_exists_lift hQ hnu hlam.le hEll f
  change MemLp (toL2 (killedResolventLinear hQ hnu hlam.le hEll f)) ∞ (volume.restrict Q) ∧ _
  simp only [killedResolventL2, ContinuousLinearMap.comp_apply, ← hu, toL2_ofH10Function]
  rw [eLpNorm_congr_ae u.toH1Function.coeFn_toScalarL2]
  obtain ⟨hm, hn⟩ := killedWeak_linf_norm hQ hnu hlam hk u hw hf
  exact ⟨hm.ae_eq u.toH1Function.coeFn_toScalarL2.symm, hn⟩

/-- The killed resolvent preserves the positive cone at every nonnegative discount. -/
theorem killedResolventL2_nonneg (hQ : IsOpenBoundedConvexDomain Q)
    (hnu : 0 < nu) (hlam : 0 ≤ lam)
    (hk : ∀ᵐ x ∂volume.restrict Q, matTranspose (k x) = -k x)
    (hEll : IsEllipticFieldOn nu A Q (fun x => nu • (1 : Mat d) + k x))
    (f : ScalarL2 Q) (hf : ∀ᵐ x ∂volume.restrict Q, 0 ≤ f x) :
    ∀ᵐ x ∂volume.restrict Q, 0 ≤ killedResolventL2 hQ hnu hlam hEll f x := by
  obtain ⟨u, hu, hw⟩ := killedResolventLinear_exists_lift hQ hnu hlam hEll f
  simp only [killedResolventL2, ContinuousLinearMap.comp_apply, ← hu, toL2_ofH10Function]
  filter_upwards [u.toH1Function.coeFn_toScalarL2, killedWeak_nonneg hQ hnu hlam hk u hw hf]
    with x hx hpos
  exact hx.symm ▸ hpos

/-- Domain comparison for the resolvent applied to the restricted load. -/
theorem killedResolventL2_domain_mono {V : Set (Vec d)}
    (hQ : IsOpenBoundedConvexDomain Q) (hV : IsOpenBoundedConvexDomain V)
    (hVne : V.Nonempty) (hVQ : V ⊆ Q) (hnu : 0 < nu) (hlam : 0 ≤ lam)
    (hk : ∀ᵐ x ∂volume.restrict Q, matTranspose (k x) = -k x)
    (hEllQ : IsEllipticFieldOn nu A Q (fun x => nu • (1 : Mat d) + k x))
    (hEllV : IsEllipticFieldOn nu B V (fun x => nu • (1 : Mat d) + k x))
    (f : ScalarL2 Q) (hf : ∀ᵐ x ∂volume.restrict Q, 0 ≤ f x) :
    let hfV := (Lp.memLp f).mono_measure (Measure.restrict_mono_set volume hVQ)
    let u := killedResolventL2 hQ hnu hlam hEllQ f
    let v := killedResolventL2 hV hnu hlam hEllV (hfV.toLp f)
    ∀ᵐ x ∂volume.restrict V, 0 ≤ v x ∧ v x ≤ u x := by
  let hfV := (Lp.memLp f).mono_measure (Measure.restrict_mono_set volume hVQ)
  obtain ⟨u, hu, hwu⟩ := killedResolventLinear_exists_lift hQ hnu hlam hEllQ f
  obtain ⟨v, hv, hwv⟩ := killedResolventLinear_exists_lift hV hnu hlam hEllV (hfV.toLp f)
  have he : (fun x => hfV.toLp f x - lam * v.toH1Function.toFun x) =ᵐ[volume.restrict V]
      fun x => f x - lam * v.toH1Function.toFun x :=
    (hfV.coeFn_toLp).mono fun x hx => congrArg (fun y => y - lam * v.toH1Function.toFun x) hx
  have hwv' : IsScalarForcedWeakSolution (fun x => nu • (1 : Mat d) + k x) V (fun x => f x - lam * v.toH1Function.toFun x)
      v.toH1Function := by
    refine ⟨hwv.1.ae_eq he, fun w => (hwv.2 w).trans ?_⟩
    exact integral_congr_ae (he.mono fun x hx => congrArg (fun y => y * w.toH1Function.toFun x) hx)
  have h := killedWeak_domain_mono hQ hV hVne hVQ hnu hlam hk hEllV u v hwu hwv' hf
  dsimp only
  simp only [killedResolventL2, ContinuousLinearMap.comp_apply, ← hu, ← hv, toL2_ofH10Function]
  filter_upwards [h, v.toH1Function.coeFn_toScalarL2,
    ae_restrict_of_ae_restrict_of_subset hVQ u.toH1Function.coeFn_toScalarL2] with x hx hVx hQx
  rwa [hVx, hQx]

omit [NeZero d] in
/-- Changing only the viscosity changes the coefficient pairing by the gradient inner product. -/
theorem killed_flux_difference {u v : H1Function Q}
    (hEllNu : IsEllipticFieldOn nu A Q (fun x => nu • (1 : Mat d) + k x))
    (hEllMu : IsEllipticFieldOn mu B Q (fun x => mu • (1 : Mat d) + k x)) :
    (∫ x in Q, vecDot (matVecMul (nu • (1 : Mat d) + k x) (u.grad x)) (v.grad x)) -
      (∫ x in Q, vecDot (matVecMul (mu • (1 : Mat d) + k x) (u.grad x)) (v.grad x)) =
      (nu - mu) * inner ℝ v.gradToHilbertVectorL2 u.gradToHilbertVectorL2 := by
  have hI₁ := integrableOn_vecDot_of_memVectorL2
    (memVectorL2_matVecMul_of_isEllipticFieldOn hEllNu u.grad_memVectorL2) v.grad_memVectorL2
  have hI₂ := integrableOn_vecDot_of_memVectorL2
    (memVectorL2_matVecMul_of_isEllipticFieldOn hEllMu u.grad_memVectorL2) v.grad_memVectorL2
  rw [← integral_sub hI₁ hI₂, real_inner_comm]
  change _ = (nu - mu) *
    inner ℝ (toHilbertVectorL2OfVecField u.grad_memVectorL2)
      (toHilbertVectorL2OfVecField v.grad_memVectorL2)
  rw [inner_toHilbertVectorL2OfVecField_eq_integral, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with x
  simp only [add_matVecMul, matVecMul_smul_one, vecDot_add_left, vecDot_smul_left]
  ring

/-- The exact two-viscosity pairing. -/
theorem killedResolventL2_twoViscosity (hQ : IsOpenBoundedConvexDomain Q)
    (hnu : 0 < nu) (hmu : 0 < mu) (hlam : 0 ≤ lam)
    (hk : ∀ᵐ x ∂volume.restrict Q, matTranspose (k x) = -k x)
    (hEllNu : IsEllipticFieldOn nu A Q (fun x => nu • (1 : Mat d) + k x))
    (hEllMu : IsEllipticFieldOn mu B Q (fun x => mu • (1 : Mat d) + k x))
    {D : ℝ} (hEllMuT : IsEllipticFieldOn mu D Q (fun x => mu • (1 : Mat d) - k x))
    (f g : ScalarL2 Q) :
    inner ℝ g (killedResolventL2 hQ hnu hlam hEllNu f - killedResolventL2 hQ hmu hlam hEllMu f) =
      -(nu - mu) * inner ℝ (gradient (killedResolventLinear hQ hmu hlam hEllMuT g))
        (gradient (killedResolventLinear hQ hnu hlam hEllNu f)) := by
  obtain ⟨u, hu, hw⟩ := killedResolventLinear_exists_lift hQ hnu hlam hEllNu f
  obtain ⟨v, hv, hwt⟩ := killedResolventLinear_exists_lift hQ hmu hlam hEllMuT g
  have h₁ := killedWeak_shifted_test hw v
  have h₂ := killedWeak_shifted_test hwt u
  have ht :
      (∫ x in Q, vecDot (matVecMul (mu • (1 : Mat d) - k x) (v.toH1Function.grad x))
          (u.toH1Function.grad x)) =
        ∫ x in Q, vecDot (matVecMul (mu • (1 : Mat d) + k x) (u.toH1Function.grad x))
          (v.toH1Function.grad x) := by
    apply integral_congr_ae
    filter_upwards [hk] with x hx
    exact (killedWeak_flux_transpose hx mu _ _).symm
  have hadj := ContinuousLinearMap.adjoint_inner_left
    (killedResolventL2 hQ hmu hlam hEllMu) f g
  rw [killedResolventL2_adjoint hQ hmu hlam hk hEllMu hEllMuT] at hadj
  rw [inner_sub_right, ← hadj]
  simp only [killedResolventL2, ContinuousLinearMap.comp_apply, ← hu, ← hv,
    toL2_ofH10Function, gradient_ofH10Function, real_inner_comm f v.toH1Function.toScalarL2]
  rw [ht, real_inner_comm u.toH1Function.toScalarL2 v.toH1Function.toScalarL2] at h₂
  linarith only [h₁, h₂, killed_flux_difference (u := u.toH1Function) (v := v.toH1Function)
    hEllNu hEllMu, neg_mul (nu - mu)
      (inner ℝ v.toH1Function.gradToHilbertVectorL2 u.toH1Function.gradToHilbertVectorL2)]

end SpontaneousStochasticity.Resolvent
