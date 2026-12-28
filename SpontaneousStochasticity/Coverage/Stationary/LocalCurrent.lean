module

public import SpontaneousStochasticity.Interfaces.Energyform
public import SpontaneousStochasticity.Statements.Defs.CurrentWithDivergence
import SpontaneousStochasticity.Energyform.Uniqueness
import SpontaneousStochasticity.Resolvent.Killed.Stream
import SpontaneousStochasticity.Viscous.Data.Series
import SpontaneousStochasticity.Twoform.Flux

/-! # The restriction of a whole-space weak resolvent and its current -/

public section

namespace SpontaneousStochasticity.Coverage

open Homogenization MeasureTheory Set TopologicalSpace
open Interfaces.Energyform
open scoped Distributions ENNReal

variable {d : ℕ} {gamma : ℝ} {hg : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32}
  {j : OmegaReg d gamma} {nu : Ioi (0 : ℝ)} {lam : ℝ}
  {f : ScalarL2 (Set.univ : Set (Vec d))}
  {u : ScalarL2 (Set.univ : Set (Vec d)) ×
    Lp (EuclideanSpace ℝ (Fin d)) 2 (volume : Measure (Vec d))}

/-- Restrict the viscous resolvent to a bounded convex domain with its physical current.
The latter has negative divergence given by the restricted source minus the discount term. -/
theorem stationary_local_current (hd : 2 ≤ d) (hlam : 0 < lam)
    (hu : isWholeSpaceWeakResolvent hg j nu lam f u)
    (Q : Opens (Vec d)) (hQ : IsOpenBoundedConvexDomain (Q : Set (Vec d))) :
    let μ := volume.restrict (Q : Set (Vec d))
    ∃ (v : H1Function (Q : Set (Vec d))) (J : CurrentWithDivergence Q),
      v.toFun = ⇑u.1 ∧ v.grad = (fun x => WithLp.ofLp (u.2 x)) ∧
      (∀ᵐ x ∂μ, J.1.1 x = nu.1 • WithLp.toLp 2 (v.grad x) +
        WithLp.toLp 2 (matVecMul (anchoredStream hg j x) (v.grad x))) ∧
      ‖J.1.2‖ ≤ 2 * ‖f‖ := by
  intro μ
  let a (x : Vec d) := nu.1 • (1 : Mat d) + anchoredStream hg j x
  let w : H1Function (Set.univ : Set (Vec d)) :=
    { toFun := u.1
      grad := fun x => WithLp.ofLp (u.2 x)
      memL2 := Lp.memLp u.1
      gradMemL2 := fun i =>
        let C := (ContinuousLinearMap.proj i : Vec d →L[ℝ] ℝ).comp
          (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d => ℝ)).toContinuousLinearMap
        (C.comp_memLp' (Lp.memLp u.2)).mono_measure Measure.restrict_le_self
      hasWeakGradient := hu.1 }
  let v := w.restrict Q.isOpen (subset_univ (Q : Set (Vec d)))
  obtain ⟨_, hell⟩ := Resolvent.killed_exists_viscous_ellipticity hQ nu.2
    (Resolvent.killed_anchoredStream_skew hg j)
    (Resolvent.killed_anchoredStream_continuous hg j).continuousOn
  have hp : MemLp (fun x => HilbertVec.ofVec (matVecMul (a x) (v.grad x))) 2 μ :=
    (HilbertVec.ofVecL d).comp_memLp'
      (memVectorL2_matVecMul_of_isEllipticFieldOn hell v.grad_memVectorL2)
  have hμ : μ ≤ volume.restrict (Set.univ : Set (Vec d)) :=
    Measure.restrict_mono (subset_univ _) le_rfl
  have hgmem := (Lp.memLp (f - lam • u.1)).mono_measure hμ
  let p := hp.toLp _
  let g := hgmem.toLp _
  have hgae : ⇑g =ᵐ[μ] fun x => f x - lam * u.1 x := by
    refine hgmem.coeFn_toLp.trans ?_
    filter_upwards [(Lp.coeFn_sub f (lam • u.1)).filter_mono (ae_mono hμ),
      (Lp.coeFn_smul lam u.1).filter_mono (ae_mono hμ)] with x hx hxu
    rw [hx, Pi.sub_apply, hxu, Pi.smul_apply, smul_eq_mul]
  refine ⟨v, ⟨(p, g), ?_⟩, rfl, rfl, ?_, ?_⟩
  · intro phi
    let ψ : 𝓓((⊤ : Opens (Vec d)), ℝ) :=
      ⟨phi, phi.contDiff, phi.hasCompactSupport, subset_univ _⟩
    let E (x : Vec d) := vecDot (matVecMul (a x) (v.grad x))
      (fun i => fderiv ℝ (⇑phi) x (basisVec i))
    let F (x : Vec d) := (f x - lam * u.1 x) * phi x
    have hE (x : Vec d) (hx : x ∉ (Q : Set (Vec d))) : E x = 0 := by
      have ht : x ∉ tsupport (⇑phi : Vec d → ℝ) := fun hmem => hx (phi.tsupport_subset hmem)
      dsimp only [E]
      rw [fderiv_of_notMem_tsupport (𝕜 := ℝ) ht]
      simp only [zero_apply, vecDot, mul_zero, Finset.sum_const_zero]
    have hF (x : Vec d) (hx : x ∉ (Q : Set (Vec d))) : F x = 0 := by
      dsimp only [F]
      rw [image_eq_zero_of_notMem_tsupport (fun hmem => hx (phi.tsupport_subset hmem)), mul_zero]
    have hphi : MemLp (⇑phi) 2 (volume : Measure (Vec d)) :=
      phi.continuous.memLp_of_hasCompactSupport phi.hasCompactSupport
    have huMul : Integrable (fun x => u.1 x * phi x) (volume : Measure (Vec d)) := by
      change Integrable (⇑u.1 * ⇑phi) volume
      simpa only [Measure.restrict_univ] using
        (Lp.memLp u.1).integrable_mul (hphi.restrict Set.univ)
    have hfMul : Integrable (fun x => f x * phi x) (volume : Measure (Vec d)) := by
      change Integrable (⇑f * ⇑phi) volume
      simpa only [Measure.restrict_univ] using
        (Lp.memLp f).integrable_mul (hphi.restrict Set.univ)
    have hFint : (∫ x, F x) = (∫ x, f x * phi x) - lam * (∫ x, u.1 x * phi x) := by
      simp only [F, sub_mul, mul_assoc]
      rw [integral_sub hfMul (huMul.const_mul _), integral_const_mul]
    have heq : (∫ x, E x) = ∫ x, F x := by
      rw [hFint]
      exact eq_sub_of_add_eq' (hu.2 ψ)
    calc
      _ = ∫ x in (Q : Set (Vec d)), E x := by
        apply integral_congr_ae
        filter_upwards [hp.coeFn_toLp] with x hx
        change p x = _ at hx
        change (∑ i, p x i * fderiv ℝ (⇑phi) x (basisVec i)) = E x
        rw [hx]
        rfl
      _ = ∫ x, E x := setIntegral_eq_integral_of_forall_compl_eq_zero hE
      _ = ∫ x, F x := heq
      _ = ∫ x in (Q : Set (Vec d)), F x :=
        (setIntegral_eq_integral_of_forall_compl_eq_zero hF).symm
      _ = _ := integral_congr_ae (hgae.mono fun _ hx => congrArg (· * _) hx.symm)
  · filter_upwards [hp.coeFn_toLp] with x hx
    change p x = _ at hx
    rw [hx]
    apply WithLp.ofLp_injective
    change matVecMul (a x) (v.grad x) =
      nu.1 • v.grad x + matVecMul (anchoredStream hg j x) (v.grad x)
    exact Twoform.twoform_matVecMul_viscous _ _ _
  · have hn := (Energyform.wholeWeakResolvent_norm_bounds hd hlam
      (u := (u.1, Energyform.wholeGradientIso.symm u.2)) (by
        simpa only [LinearIsometryEquiv.apply_symm_apply, Prod.mk.eta] using hu)).1
    have hlamn : lam * ‖u.1‖ ≤ ‖f‖ := (le_inv_mul_iff₀ hlam).mp hn
    calc
      ‖g‖ ≤ ‖f - lam • u.1‖ := by
        rw [Lp.norm_def, Lp.norm_def, eLpNorm_congr_ae hgmem.coeFn_toLp]
        exact ENNReal.toReal_mono (Lp.eLpNorm_ne_top _) (eLpNorm_mono_measure _ hμ)
      _ ≤ ‖f‖ + lam * ‖u.1‖ := by
        simpa only [norm_smul, Real.norm_of_nonneg hlam.le] using norm_sub_le f (lam • u.1)
      _ ≤ 2 * ‖f‖ := by linarith only [hlamn]

end SpontaneousStochasticity.Coverage
