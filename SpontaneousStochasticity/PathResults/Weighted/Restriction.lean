module

public import SpontaneousStochasticity.PathResults.Interfaces.Elliptic
import SpontaneousStochasticity.Energyform.TestExtension
import Homogenization.Sobolev.W1p.ZeroExtensionGraph
import Homogenization.Sobolev.H1.BasicLemmas
import Homogenization.Ambient.CoefficientFieldHilbert

/-! # Localization of the weak whole-space equation at positive discount -/

public section

namespace SpontaneousStochasticity.PathResults.Weighted

open Homogenization MeasureTheory Set TopologicalSpace DivergenceFormProcess.Form
open scoped Distributions

variable {d : ℕ} {γ : ℝ} {Q : Set (Vec d)}

theorem whole_mem (u : ScalarL2 (univ : Set (Vec d))) : MemLp (⇑u) 2 volume :=
  (Lp.memLp u).mono_measure (Measure.restrict_univ.ge)

/-- Restriction to a bounded convex open domain gives the scalar weak
equation on every zero-trace Sobolev test, with no trace condition on the
solution itself. -/
theorem whole_restriction (hd : 2 ≤ d) (hg : 0 < γ ∧ γ ≤ (1 : ℝ) / 32)
    (j : OmegaReg d γ) (ν : Ioi (0 : ℝ)) (lam : ℝ)
    (f : ScalarL2 (univ : Set (Vec d)))
    (p : ScalarL2 (univ : Set (Vec d)) × Lp (EuclideanSpace ℝ (Fin d)) 2 (volume : Measure (Vec d)))
    (hp : Interfaces.Energyform.isWholeSpaceWeakResolvent hg j ν lam f p)
    (hQ : IsOpenBoundedConvexDomain Q) :
    ∃ u : H1Function Q, u.toFun = ⇑p.1 ∧ u.grad = (fun x => WithLp.ofLp (p.2 x)) ∧
      IsScalarForcedWeakSolution (fun x => ν.1 • (1 : Mat d) + anchoredStream hg j x) Q
        (fun x => f x - lam * u x) u := by
  let D := fun x => WithLp.ofLp (p.2 x)
  let g := fun x => f x - lam * p.1 x
  have hD (K : Set (Vec d)) : MemVectorL2 K D :=
    ((HilbertVec.continuousLinearEquivVec d).toContinuousLinearMap.comp_memLp'
      (Lp.memLp p.2)).mono_measure Measure.restrict_le_self
  have hmem : MemLp g 2 volume := (whole_mem f).sub ((whole_mem p.1).const_mul lam)
  let u : H1Function Q := ⟨⇑p.1, D, (whole_mem p.1).restrict Q, (hD Q).eval,
    hp.1.restrict hQ.isOpen (subset_univ Q)⟩
  refine ⟨u, rfl, rfl, hmem.restrict Q, ?_⟩
  intro t
  let T := t.extendByZeroToOpenSuperset hQ.isOpen.measurableSet isOpen_univ (subset_univ Q)
  have hTsupp : tsupport (⇑T.toH1Function) ⊆ closure Q := by
    apply closure_mono
    intro x hx
    by_contra hn
    exact hx (t.zeroExtension_apply_of_not_mem hn)
  have hTcomp : HasCompactSupport (⇑T.toH1Function) :=
    hQ.isBoundedDomain.isBounded.isCompact_closure.of_isClosed_subset (isClosed_tsupport _) hTsupp
  have hl (K : Set (Vec d)) (_ : IsCompact K) (_ : K ⊆ (⊤ : Opens (Vec d))) :
      MemL2On K (⇑p.1) ∧ MemL2On K g ∧ GradMemL2On K D :=
    ⟨(whole_mem p.1).restrict K, hmem.restrict K, (hD K).eval⟩
  let F := fun x => matVecMul (ν.1 • (1 : Mat d) + anchoredStream hg j x) (D x)
  have hSmooth (φ : 𝓓((⊤ : Opens (Vec d)), ℝ)) :
      (∫ x in (⊤ : Opens (Vec d)), g x * φ x) =
        ∫ x in (⊤ : Opens (Vec d)), vecDot (F x) (fun i => fderiv ℝ (⇑φ) x (basisVec i)) := by
    have hφ : MemLp (⇑φ) 2 volume := φ.continuous.memLp_of_hasCompactSupport φ.hasCompactSupport
    have h := hp.2 φ
    change (∫ x in Set.univ, (f x - lam * p.1 x) * φ x) = ∫ x in Set.univ, _
    have hi : Integrable (fun x => f x * φ x) := (whole_mem f).integrable_mul hφ
    have hj : Integrable (fun x => p.1 x * φ x) := (whole_mem p.1).integrable_mul hφ
    simp only [Measure.restrict_univ, sub_mul, mul_assoc]
    rw [integral_sub hi (hj.const_mul lam), integral_const_mul]
    exact sub_eq_of_eq_add' h.symm
  have h := Energyform.dissTestExtensionStmt_cond d hd ⊤ γ hg j ν
    (⇑p.1) g D hp.1 hl hSmooth T.toH1Function hTcomp (subset_univ _)
  have hvalue (x : Vec d) (hx : x ∉ Q) : T.toH1Function x = 0 :=
    t.zeroExtension_apply_of_not_mem hx
  have hgrad (x : Vec d) (hx : x ∉ Q) : T.toH1Function.grad x = 0 :=
    t.zeroExtensionGrad_apply_of_not_mem hx
  let L (x : Vec d) := g x * T.toH1Function x
  let R (x : Vec d) := vecDot (F x) (T.toH1Function.grad x)
  change (∫ x in Set.univ, L x) = ∫ x in Set.univ, R x at h
  rw [Measure.restrict_univ,
    ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Q) (f := L)
      (fun x hx => by dsimp only [L]; rw [hvalue x hx, mul_zero]),
    ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Q) (f := R)
      (fun x hx => by dsimp only [R]; rw [hgrad x hx, vecDot_zero_right])] at h
  refine Eq.trans ?_ (h.symm.trans ?_)
  · apply integral_congr_ae
    filter_upwards [ae_restrict_mem hQ.isOpen.measurableSet] with x hx
    exact congrArg (vecDot (F x)) (t.zeroExtensionGrad_apply_of_mem hx).symm
  · apply integral_congr_ae
    filter_upwards [ae_restrict_mem hQ.isOpen.measurableSet] with x hx
    exact congrArg (g x * ·) (t.zeroExtension_apply_of_mem hx)

end SpontaneousStochasticity.PathResults.Weighted
