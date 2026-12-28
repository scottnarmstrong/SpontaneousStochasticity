module

public import SpontaneousStochasticity.Resolvent.Killed.Resolvent
public import SpontaneousStochasticity.Resolvent.Representative
import SpontaneousStochasticity.Resolvent.Killed.Stream
import Mathlib.MeasureTheory.Measure.OpenPos

/-!
# Continuous representatives of the killed resolvent

The class determines the continuous function on the cube, and the zero
Dirichlet values determine it on the boundary.
-/

public section

namespace SpontaneousStochasticity.Resolvent

open DivergenceFormProcess.Form Homogenization MeasureTheory
open ZeroTraceSobolev
open scoped ENNReal

variable {d : ℕ} {gamma : ℝ} {Q : Set (Vec d)} {nu lam : ℝ}

/-- Two continuous representatives with the same class and boundary values agree. -/
theorem killed_rep_ext (hQ : IsOpen Q) {v w : C(closure Q, ℝ)}
    (hb : ∀ x : closure Q, (x : Vec d) ∉ Q → v x = w x)
    (hae : ∀ᵐ x ∂volume.restrict Q, ∀ hx : x ∈ closure Q, v ⟨x, hx⟩ = w ⟨x, hx⟩) :
    v = w := by
  classical
  let extend (f : C(closure Q, ℝ)) (x : Vec d) : ℝ :=
    if hx : x ∈ closure Q then f ⟨x, hx⟩ else 0
  have he (f : C(closure Q, ℝ)) (x : Vec d) (hx : x ∈ closure Q) :
      extend f x = f ⟨x, hx⟩ := dite_eq_left hx
  have hc (f : C(closure Q, ℝ)) : ContinuousOn (extend f) (closure Q) := by
    refine continuousOn_iff_continuous_domRestrict.2 (f.continuous.congr ?_)
    exact fun x => (he f x x.property).symm
  have h : extend v =ᵐ[volume.restrict Q] extend w := by
    filter_upwards [hae, ae_restrict_mem hQ.measurableSet] with x hx hxQ
    rw [he v x (subset_closure hxQ), he w x (subset_closure hxQ), hx]
  have hEq := Measure.eqOn_open_of_ae_eq h hQ
    ((hc v).mono subset_closure) ((hc w).mono subset_closure)
  ext x
  by_cases hx : (x : Vec d) ∈ Q
  · have hh := hEq hx
    rwa [he v x x.property, he w x x.property] at hh
  · exact hb x hx

/-- Bounded scalar data give a unique continuous Dirichlet representative. -/
theorem existsUnique_killedResolventRep [NeZero d] (hd : 2 ≤ d)
    (hgamma : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32) (j : OmegaReg d gamma)
    (z : Vec d) {r : ℝ} (hr : 0 < r) (hnu : 0 < nu) (hlam : 0 ≤ lam)
    (f : ScalarL2 (openCube z r)) (hf : MemLp f ∞ (volume.restrict (openCube z r))) :
    ∃! v : C(closure (openCube z r), ℝ),
      (∀ x : closure (openCube z r), (x : Vec d) ∉ openCube z r → v x = 0) ∧
      (∀ᵐ x ∂volume.restrict (openCube z r), ∀ hx : x ∈ closure (openCube z r),
        toL2 (killedResolvent hgamma j z r hnu hlam f) x = v ⟨x, hx⟩) := by
  obtain ⟨u, hclass, hu⟩ := killedResolvent_exists_weak_lift hgamma j z r hnu hlam f
  have hc := killed_anchoredStream_continuous hgamma j
  have ha : Measurable (fun x => nu • (1 : Mat d) + anchoredStream hgamma j x) :=
    (continuous_const.add hc).measurable
  obtain ⟨v, hb, hv⟩ := killedWeak_discounted_boundary_rep hd z hr hnu hlam ha
    (killed_anchoredStream_skew hgamma j) hc.continuousOn hf hu
  have hv' : ∀ᵐ x ∂volume.restrict (openCube z r), ∀ hx : x ∈ closure (openCube z r),
      toL2 (killedResolvent hgamma j z r hnu hlam f) x = v ⟨x, hx⟩ := by
    rw [← hclass, toL2_ofH10Function]
    filter_upwards [u.toH1Function.coeFn_toScalarL2, hv] with x hx hV hxQ
    exact hx.trans (hV hxQ)
  refine ⟨v, ⟨hb, hv'⟩, fun w hw => ?_⟩
  apply killed_rep_ext (killed_openCube_domain z r).isOpen
    (fun x hx => (hw.1 x hx).trans (hb x hx).symm)
  filter_upwards [hw.2, hv'] with x hwx hvx hx
  exact (hwx hx).symm.trans (hvx hx)

/-- The continuous Dirichlet representative on the closed cube. -/
@[expose] noncomputable def killedResolventRep [NeZero d] (hd : 2 ≤ d)
    (hgamma : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32) (j : OmegaReg d gamma)
    (z : Vec d) {r : ℝ} (hr : 0 < r) (hnu : 0 < nu) (hlam : 0 ≤ lam)
    (f : ScalarL2 (openCube z r)) (hf : MemLp f ∞ (volume.restrict (openCube z r))) :
    C(closure (openCube z r), ℝ) :=
  Classical.choose (existsUnique_killedResolventRep hd hgamma j z hr hnu hlam f hf)

theorem killedResolventRep_spec [NeZero d] (hd : 2 ≤ d)
    (hgamma : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32) (j : OmegaReg d gamma)
    (z : Vec d) {r : ℝ} (hr : 0 < r) (hnu : 0 < nu) (hlam : 0 ≤ lam)
    (f : ScalarL2 (openCube z r)) (hf : MemLp f ∞ (volume.restrict (openCube z r)))
    (v : C(closure (openCube z r), ℝ)) :
    ((∀ x : closure (openCube z r), (x : Vec d) ∉ openCube z r → v x = 0) ∧
      (∀ᵐ x ∂volume.restrict (openCube z r), ∀ hx : x ∈ closure (openCube z r),
        toL2 (killedResolvent hgamma j z r hnu hlam f) x = v ⟨x, hx⟩)) ↔
      v = killedResolventRep hd hgamma j z hr hnu hlam f hf := by
  let h := existsUnique_killedResolventRep hd hgamma j z hr hnu hlam f hf
  exact ⟨(Classical.choose_spec h).2 v, fun he => he ▸ (Classical.choose_spec h).1⟩

end SpontaneousStochasticity.Resolvent
