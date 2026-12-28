module

public import SpontaneousStochasticity.Resolvent.Killed.Variational
public import SpontaneousStochasticity.Statements.Defs.AnchoredStream
import SpontaneousStochasticity.Resolvent.Killed.Stream
import SpontaneousStochasticity.Resolvent.Weak
import Algsuperdiff.StochasticProcess.Common.Regularity.Freezing.BoundaryFreezingRadius

/-!
# Killed resolvents on Sobolev classes

The sample resolvent is the unique zero-trace class for the paper's anchored
stream. Its characterization also compares it with the linear solution
operator and with pointwise weak solutions.
-/

public section

namespace SpontaneousStochasticity.Resolvent

open DivergenceFormProcess.Form Homogenization MeasureTheory
open Algsuperdiff.StochasticProcess.Common.Regularity.Freezing
open ZeroTraceSobolev

variable {d : ℕ} {gamma : ℝ} {a : CoeffField d} {Q : Set (Vec d)} {nu upper lam : ℝ}

theorem killed_viscous_symmPart {k : Mat d} (hk : matTranspose k = -k) (nu : ℝ) :
    symmPart (nu • (1 : Mat d) + k) = nu • (1 : Mat d) := by
  rw [symmPart_eq_smul_add_transpose]
  change (1 / 2 : ℝ) • (nu • (1 : Mat d) + k + Matrix.transpose (nu • (1 : Mat d) + k)) =
    nu • (1 : Mat d)
  rw [Matrix.transpose_add, Matrix.transpose_smul, Matrix.transpose_one, ← matTranspose, hk]
  have hsum : nu • (1 : Mat d) + k + (nu • (1 : Mat d) + -k) =
      nu • (1 : Mat d) + nu • (1 : Mat d) := by abel
  rw [hsum, ← add_smul, smul_smul]
  congr 1
  ring

/-- A continuous skew field on the closed domain gives an ellipticity certificate. -/
theorem killed_exists_viscous_ellipticity (hQ : IsOpenBoundedConvexDomain Q)
    (hnu : 0 < nu) {k : CoeffField d} (hk : ∀ x, matTranspose (k x) = -k x)
    (hc : ContinuousOn k (closure Q)) :
    ∃ upper, IsEllipticFieldOn nu upper Q (fun x => nu • (1 : Mat d) + k x) := by
  refine exists_isEllipticFieldOn_of_symmPart_eq_of_isCompact hQ.isOpen.measurableSet
    hQ.isBoundedDomain.isBounded.isCompact_closure subset_closure hnu
    (fun x => killed_viscous_symmPart (hk x) nu) ?_
  simpa only [add_comm (nu • (1 : Mat d)), add_sub_cancel_right] using hc

/-- The general killed resolvent, as a bounded linear map into the Sobolev carrier. -/
@[expose] noncomputable def killedResolventLinear [NeZero d] (hQ : IsOpenBoundedConvexDomain Q)
    (hnu : 0 < nu) (hlam : 0 ≤ lam) (hEll : IsEllipticFieldOn nu upper Q a) :
    ScalarL2 Q →L[ℝ] ZeroTraceSobolev Q :=
  (killedLoadSolution hQ hnu hlam hEll).comp (ContinuousLinearMap.inl ℝ _ _)

theorem killedResolventLinear_weak_iff [NeZero d] (hQ : IsOpenBoundedConvexDomain Q)
    (hnu : 0 < nu) (hlam : 0 ≤ lam) (hEll : IsEllipticFieldOn nu upper Q a)
    (f : ScalarL2 Q) (u : ZeroTraceSobolev Q) :
    IsAlphaShiftedWeakSolution a Q lam f u ↔ u = killedResolventLinear hQ hnu hlam hEll f := by
  simpa only [IsAlphaShiftedWeakSolution, inner_zero_left, sub_zero, killedResolventLinear,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.inl_apply] using
    killedLoadSolution_spec hQ hnu hlam hEll f 0 u

/-- The sample weak equation determines exactly one Sobolev class. -/
theorem existsUnique_killedWeak_anchored [NeZero d]
    (hgamma : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32) (j : OmegaReg d gamma)
    (z : Vec d) (r : ℝ) (hnu : 0 < nu) (hlam : 0 ≤ lam) (f : ScalarL2 (openCube z r)) :
    ∃! u : ZeroTraceSobolev (openCube z r),
      IsAlphaShiftedWeakSolution (fun x => nu • (1 : Mat d) + anchoredStream hgamma j x)
        (openCube z r) lam f u := by
  obtain ⟨_, hEll⟩ := killed_exists_viscous_ellipticity (killed_openCube_domain z r)
    hnu (killed_anchoredStream_skew hgamma j) (killed_anchoredStream_continuous hgamma j).continuousOn
  exact existsUnique_killedWeak (killed_openCube_domain z r) hnu hlam hEll f

/-- The sample-indexed killed resolvent. -/
@[expose] noncomputable def killedResolvent [NeZero d]
    (hgamma : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32) (j : OmegaReg d gamma)
    (z : Vec d) (r : ℝ) (hnu : 0 < nu) (hlam : 0 ≤ lam) (f : ScalarL2 (openCube z r)) :
    ZeroTraceSobolev (openCube z r) :=
  Classical.choose (existsUnique_killedWeak_anchored hgamma j z r hnu hlam f)

theorem killedResolvent_weak_iff [NeZero d]
    (hgamma : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32) (j : OmegaReg d gamma)
    (z : Vec d) (r : ℝ) (hnu : 0 < nu) (hlam : 0 ≤ lam) (f : ScalarL2 (openCube z r))
    (u : ZeroTraceSobolev (openCube z r)) :
    IsAlphaShiftedWeakSolution (fun x => nu • (1 : Mat d) + anchoredStream hgamma j x)
        (openCube z r) lam f u ↔ u = killedResolvent hgamma j z r hnu hlam f := by
  let h := existsUnique_killedWeak_anchored hgamma j z r hnu hlam f
  exact ⟨(Classical.choose_spec h).2 u, fun he => he ▸ (Classical.choose_spec h).1⟩

/-- Every weak representative maps to the sample class. -/
theorem killedResolvent_eq_of_weak_lift [NeZero d]
    (hgamma : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32) (j : OmegaReg d gamma)
    (z : Vec d) (r : ℝ) (hnu : 0 < nu) (hlam : 0 ≤ lam) (f : ScalarL2 (openCube z r))
    (u : H10Function (openCube z r))
    (hu : IsScalarForcedWeakSolution (fun x => nu • (1 : Mat d) + anchoredStream hgamma j x)
      (openCube z r) (fun x => f x - lam * u.toH1Function.toFun x) u.toH1Function) :
    ofH10Function u = killedResolvent hgamma j z r hnu hlam f :=
  (killedResolvent_weak_iff hgamma j z r hnu hlam f _).1
    ((killed_weak_lift_iff (killed_openCube_domain z r) f u).2 hu)

/-- The sample class has a representative that solves the pointwise weak equation. -/
theorem killedResolvent_exists_weak_lift [NeZero d]
    (hgamma : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32) (j : OmegaReg d gamma)
    (z : Vec d) (r : ℝ) (hnu : 0 < nu) (hlam : 0 ≤ lam) (f : ScalarL2 (openCube z r)) :
    ∃ u : H10Function (openCube z r), ofH10Function u = killedResolvent hgamma j z r hnu hlam f ∧
      IsScalarForcedWeakSolution (fun x => nu • (1 : Mat d) + anchoredStream hgamma j x)
        (openCube z r) (fun x => f x - lam * u.toH1Function.toFun x) u.toH1Function := by
  obtain ⟨u, hu⟩ := killed_exists_h10_lift (killed_openCube_domain z r)
    (killedResolvent hgamma j z r hnu hlam f)
  exact ⟨u, hu, (killed_weak_lift_iff (killed_openCube_domain z r) f u).1
    ((killedResolvent_weak_iff hgamma j z r hnu hlam f _).2 hu)⟩

/-- Adding a constant skew matrix to the sample coefficient leaves the class unchanged. -/
theorem killedResolvent_gauge [NeZero d]
    (hgamma : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32) (j : OmegaReg d gamma)
    (z : Vec d) (r : ℝ) (hnu : 0 < nu) (hlam : 0 ≤ lam) (f : ScalarL2 (openCube z r))
    {K : Mat d} (hK : matTranspose K = -K) (u : ZeroTraceSobolev (openCube z r)) :
    IsAlphaShiftedWeakSolution (fun x => nu • (1 : Mat d) + anchoredStream hgamma j x + K)
        (openCube z r) lam f u ↔ u = killedResolvent hgamma j z r hnu hlam f := by
  obtain ⟨v, rfl⟩ := killed_exists_h10_lift (killed_openCube_domain z r) u
  rw [killed_weak_lift_iff (killed_openCube_domain z r),
    ← killedResolvent_weak_iff, killed_weak_lift_iff (killed_openCube_domain z r)]
  exact killedWeak_add_skew_const hK

/-- The full sample resolvent is zero outside the regularity event. -/
@[expose] noncomputable def killedResolventOnSamples [NeZero d]
    (hgamma : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32) (j : ShellSequence d)
    (z : Vec d) (r : ℝ) (hnu : 0 < nu) (hlam : 0 ≤ lam) (f : ScalarL2 (openCube z r)) :
    ZeroTraceSobolev (openCube z r) :=
  open Classical in
  if hj : j ∈ OmegaReg d gamma then killedResolvent hgamma ⟨j, hj⟩ z r hnu hlam f else 0

end SpontaneousStochasticity.Resolvent
