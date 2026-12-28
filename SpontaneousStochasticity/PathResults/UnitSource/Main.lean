module

public import SpontaneousStochasticity.PathResults.Interfaces.CubeEstimates
public import SpontaneousStochasticity.UniformRates.Interfaces.Continuity
import all SpontaneousStochasticity.Resolvent.Killed.BoundedCoefficient
import Algsuperdiff.Section5.Support.ShellPerturbation
import Algsuperdiff.StochasticProcess.Common.DivergenceForm.WholeSpace.ExitMeanValueIdentificationGreen

/-! # The continuous unit-load resolvent on an open cube

The skew field need only be continuous inside the cube. Lemma 3.6 gives
boundary values for the solution, so its extension by zero is continuous
on the whole space.
-/

public section

namespace SpontaneousStochasticity.PathResults.UnitSource

open DivergenceFormProcess.Form Homogenization MeasureTheory Pairing Resolvent Set
open ZeroTraceSobolev
open scoped ENNReal Matrix.Norms.Elementwise

variable {d : ℕ} {Q : Set (Vec d)}

private theorem zero_extension (hQ : IsOpen Q) (v : C(closure Q, ℝ))
    (hv : ∀ x : closure Q, x.1 ∉ Q → v x = 0) :
    Continuous (pairingClosedMapExtension v) ∧
      ∀ x ∉ Q, pairingClosedMapExtension v x = 0 := by
  classical
  have hoff (x : Vec d) (hx : x ∉ Q) : pairingClosedMapExtension v x = 0 := by
    by_cases hc : x ∈ closure Q
    · rw [pairingClosedMapExtension, dite_eq_left hc]
      exact hv ⟨x, hc⟩ hx
    · rw [pairingClosedMapExtension, dite_eq_right hc]
  have hc : ContinuousOn (pairingClosedMapExtension v) Qᶜ :=
    continuousOn_const.congr fun x hx => hoff x hx
  refine ⟨continuousOn_univ.mp ?_, hoff⟩
  apply ((continuousOn_pairingClosedMapExtension v).union_of_isClosed hc
    isClosed_closure hQ.isClosed_compl).mono
  intro x _
  by_cases hx : x ∈ Q
  · exact Or.inl (subset_closure hx)
  · exact Or.inr hx

/-- Lift the scalar resolvent to a zero-trace function and restore the
original pointwise datum in the weak equation. -/
private theorem weak_representative [NeZero d] (hQ : IsOpenBoundedConvexDomain Q)
    {ν lam : ℝ} (hν : 0 < ν) (hlam : 0 ≤ lam) {k : CoeffField d}
    (hk : MemLp k ∞ (volume.restrict Q))
    (hs : ∀ᵐ x ∂volume.restrict Q, matTranspose (k x) = -k x)
    {f : Vec d → ℝ} {F : ScalarL2 Q} (hF : ⇑F =ᵐ[volume.restrict Q] f)
    (v : C(closure Q, ℝ)) (hv : ∀ x : closure Q, x.1 ∉ Q → v x = 0)
    (he : killedSkewResolventL2 hQ hν hlam hk F =ᵐ[volume.restrict Q]
      pairingClosedMapExtension v) :
    represents Q ν lam k f (pairingClosedMapExtension v) := by
  obtain ⟨hc, hz⟩ := zero_extension hQ.isOpen v hv
  obtain ⟨u, hu⟩ := killed_exists_h10_lift hQ (killedSkewResolventLinear hQ hν hlam hk F)
  refine ⟨hc, hz, u, ?_, ?_⟩
  · have hval := congrArg (fun w : ZeroTraceSobolev Q => toL2 w) hu
    change toL2 (ofH10Function u) = killedSkewResolventL2 hQ hν hlam hk F at hval
    rw [toL2_ofH10Function] at hval
    rw [← hval] at he
    exact u.toH1Function.coeFn_toScalarL2.symm.trans he
  · have hw := (killedSkewResolventLinear_weak_iff hQ hν hlam hk hs F _).mpr hu
    refine IsScalarForcedWeakSolution.congr_datum ((killed_weak_lift_iff hQ F u).mp hw) ?_
    filter_upwards [hF] with x hx
    rw [hx]

/-- Lemma 3.6 with unit source, as used in Lemma 7.7. A bounded skew
field continuous on the open cube gives a discounted weak solution
whose zero extension has a continuous representative. -/
theorem unitSource (h : UniformRates.cubeHolderStmt) : unitSourceStmt := by
  intro d hd z r ν lam hr hν hlam Q k hc hs hb
  let : NeZero d := ⟨Nat.ne_of_gt (lt_of_lt_of_le Nat.zero_lt_two hd)⟩
  have hQ : IsOpenBoundedConvexDomain Q := killed_openCube_domain z r
  let : IsFiniteMeasure (volume.restrict Q) := hQ.isFiniteMeasure_restrict_volume
  have hmem := ae_restrict_mem (μ := volume) hQ.isOpen.measurableSet
  obtain ⟨B, hB⟩ := hb
  have hk : MemLp k ∞ (volume.restrict Q) := by
    apply memLp_top_of_bound (hc.aestronglyMeasurable hQ.isOpen.measurableSet) B
    filter_upwards [hmem] with x hx
    exact (Algsuperdiff.Section5.Support.norm_le_matrixOperatorNorm _).trans (hB x hx)
  have hskew : ∀ᵐ x ∂volume.restrict Q, matTranspose (k x) = -k x := hmem.mono hs
  let F : ScalarL2 Q := Lp.const 2 (volume.restrict Q) (1 : ℝ)
  have hF : ⇑F =ᵐ[volume.restrict Q] fun _ => 1 := Lp.coeFn_const 2 _ (1 : ℝ)
  have hbound : MemLp F ∞ (volume.restrict Q) := (memLp_const (1 : ℝ)).ae_eq hF.symm
  obtain ⟨v, hz, he, -⟩ := (h d hd).2 z r hr k hk hskew lam hlam.le F hbound
  exact ⟨_, weak_representative hQ hν hlam.le hk hskew hF (v ⟨ν, hν⟩)
    (hz ⟨ν, hν⟩) (he ⟨ν, hν⟩)⟩

end SpontaneousStochasticity.PathResults.UnitSource
