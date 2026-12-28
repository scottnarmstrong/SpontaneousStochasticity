module

public import SpontaneousStochasticity.PathResults.Interfaces.Heat
import SpontaneousStochasticity.Resolvent.Killed.CubeHolder
import SpontaneousStochasticity.Resolvent.Killed.Operator
import SpontaneousStochasticity.Resolvent.Weak
import SpontaneousStochasticity.Resolvent.Boundary
import Algsuperdiff.StochasticProcess.Common.DivergenceForm.WholeSpace.ExitMeanValueIdentificationGreen

/-! # Continuous representatives of the real Green operator

The positive linear operator on scalar L² identifies all representatives, even
when neither the coefficient nor the load is measurable outside the cube.
-/

public section

namespace SpontaneousStochasticity.PathResults.GreenOperator

open DivergenceFormProcess.Form Homogenization MeasureTheory Resolvent Set
open ZeroTraceSobolev
open scoped ENNReal

variable {d : ℕ} {Q : Set (Vec d)} {ν : ℝ} {k : CoeffField d}

/-- Real solutions exist for all bounded loads and agree almost everywhere
with a single positive linear operator on L². -/
structure ScalarTheory (Q : Set (Vec d)) (ν : ℝ) (k : CoeffField d) : Prop where
  solve : ∀ f, MemLp f ∞ (volume.restrict Q) → ∃ v, represents Q ν 0 k f v
  operator : ∃ R : ScalarL2 Q →L[ℝ] ScalarL2 Q,
    (∀ F, (∀ᵐ x ∂volume.restrict Q, 0 ≤ F x) → ∀ᵐ x ∂volume.restrict Q, 0 ≤ R F x) ∧
    ∀ f v, represents Q ν 0 k f v →
      ∃ F : ScalarL2 Q, F =ᵐ[volume.restrict Q] f ∧ R F =ᵐ[volume.restrict Q] v

private theorem extend_zero (ho : IsOpen Q) (w : C(closure Q, ℝ))
    (hw : ∀ x : closure Q, (x : Vec d) ∉ Q → w x = 0) :
    ∃ v : Vec d → ℝ, Continuous v ∧ (∀ x ∉ Q, v x = 0) ∧
      ∀ x : closure Q, v x = w x := by
  classical
  let v (x : Vec d) := if hx : x ∈ closure Q then w ⟨x, hx⟩ else 0
  have he (x : closure Q) : v x = w x := dite_eq_left x.property
  have hz (x : Vec d) (hx : x ∉ Q) : v x = 0 := by
    by_cases h : x ∈ closure Q
    · exact (he ⟨x, h⟩).trans (hw _ hx)
    · exact dite_eq_right h
  have hc : ContinuousOn v (closure Q) :=
    continuousOn_iff_continuous_domRestrict.mpr (w.continuous.congr fun x => (he x).symm)
  have hc' : ContinuousOn v Qᶜ := continuousOn_const.congr fun x hx => hz x hx
  refine ⟨v, continuousOn_univ.mp ?_, hz, he⟩
  apply (hc.union_of_isClosed hc' isClosed_closure ho.isClosed_compl).mono
  exact fun x _ => or_iff_not_imp_left.mpr fun h hx => h (subset_closure hx)

private theorem change_load {a : CoeffField d} {f : Vec d → ℝ}
    {F : ScalarL2 Q} (he : F =ᵐ[volume.restrict Q] f) (u : H10Function Q) :
    IsScalarForcedWeakSolution a Q (fun x => F x - 0 * u.toH1Function.toFun x) u.toH1Function ↔
    IsScalarForcedWeakSolution a Q f u.toH1Function := by
  simp only [zero_mul, sub_zero]
  exact ⟨fun h => h.congr_datum he.symm, fun h => h.congr_datum he⟩

private theorem of_extension [NeZero d] (hd : 2 ≤ d) (z : Vec d) {r : ℝ} (hr : 0 < r)
    (hν : 0 < ν) {b : CoeffField d} (hm : Measurable b)
    (hc : ContinuousOn b (closure (openCube z r)))
    (hs : ∀ x, matTranspose (b x) = -b x)
    (he : EqOn b k (closure (openCube z r))) :
    ScalarTheory (openCube z r) ν k := by
  let Q := openCube z r
  have hQ := killed_openCube_domain z r
  let := hQ.isFiniteMeasure_restrict_volume
  let a := fun x => ν • (1 : Mat d) + b x
  have hag : a =ᵐ[volume.restrict Q] fun x => ν • (1 : Mat d) + k x := by
    filter_upwards [ae_restrict_mem hQ.isOpen.measurableSet] with x hx
    exact congrArg (ν • (1 : Mat d) + ·) (he (subset_closure hx))
  obtain ⟨A, hA⟩ := killed_exists_viscous_ellipticity hQ hν hs hc
  constructor
  · intro f hf
    have hf₂ := hf.mono_exponent (show (2 : ℝ≥0∞) ≤ ∞ from le_top)
    obtain ⟨u, -, hu⟩ := killedResolventLinear_exists_lift hQ hν (le_refl 0) hA (hf₂.toLp f)
    have hw := (change_load hf₂.coeFn_toLp u).mp hu
    have hac : ContinuousOn (fun x => a x - ν • (1 : Mat d)) (closure Q) := by
      simpa only [a, add_comm (ν • (1 : Mat d)), add_sub_cancel_right] using hc
    obtain ⟨w, hb, hw'⟩ := killedWeak_boundary_rep hd z hr hν
      (a := a) (measurable_const.add hm) (fun x => killed_viscous_symmPart (hs x) ν)
      hac hf hw
    obtain ⟨v, hv, hz, heq⟩ := extend_zero hQ.isOpen w hb
    refine ⟨v, hv, hz, u, ?_, ?_⟩
    · filter_upwards [ae_restrict_mem hQ.isOpen.measurableSet, hw'] with x hx hx'
      exact (hx' (subset_closure hx)).trans (heq ⟨x, subset_closure hx⟩).symm
    · simpa only [zero_mul, sub_zero] using (killedWeak_congr_coeff hag).mp hw
  · refine ⟨killedResolventL2 hQ hν (le_refl 0) hA,
      killedResolventL2_nonneg hQ hν (le_refl 0) (Filter.Eventually.of_forall hs) hA, ?_⟩
    rintro f v ⟨-, -, u, huv, hw⟩
    simp only [zero_mul, sub_zero] at hw
    have hf : MemLp f 2 (volume.restrict Q) := hw.1
    let F : ScalarL2 Q := hf.toLp f
    have hF : F =ᵐ[volume.restrict Q] f := hf.coeFn_toLp
    have hu := (change_load hF u).mpr ((killedWeak_congr_coeff hag).mpr hw)
    have heq := (killedResolventLinear_weak_iff hQ hν (le_refl 0) hA F _).mp
      ((killed_weak_lift_iff hQ F u).mpr hu)
    refine ⟨F, hF, ?_⟩
    rw [killedResolventL2, ContinuousLinearMap.comp_apply, ← heq, toL2_ofH10Function]
    exact u.toH1Function.coeFn_toScalarL2.trans huv

/-- The skew condition extends to the boundary by continuity, so the real
Dirichlet theory applies to coefficients prescribed only on the closed cube. -/
theorem scalarTheory (hd : 2 ≤ d) (z : Vec d) {r : ℝ} (hr : 0 < r)
    (hν : 0 < ν) (hc : ContinuousOn k (closure (openCube z r)))
    (hs : ∀ x ∈ openCube z r, matTranspose (k x) = -k x) :
    ScalarTheory (openCube z r) ν k := by
  let : NeZero d := ⟨by omega⟩
  have he : EqOn (fun x => matTranspose (k x)) (fun x => -k x) (openCube z r) :=
    fun x hx => hs x hx
  have ht : ContinuousOn (fun x => matTranspose (k x)) (closure (openCube z r)) := by
    exact (show Continuous (fun m : Mat d => m.transpose) by fun_prop).comp_continuousOn hc
  have hcl := he.of_subset_closure ht hc.neg subset_closure (Subset.refl _)
  obtain ⟨b, hm, hb, hsk, heq⟩ := killed_continuous_coeff_extension
    isClosed_closure.measurableSet hc (fun _ hx => hcl hx)
  exact of_extension hd z hr hν hm hb hsk heq

end SpontaneousStochasticity.PathResults.GreenOperator
