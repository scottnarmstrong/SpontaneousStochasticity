module

public import SpontaneousStochasticity.Deductions.InterfacesViscous
public import SpontaneousStochasticity.UniformRates.Interfaces.Continuity
import Algsuperdiff.StochasticProcess.Common.DivergenceForm.WholeSpace.ExitMeanValueIdentificationGreen
import all SpontaneousStochasticity.Resolvent.Killed.BoundedCoefficient

/-! # Continuous zero-trace representatives for smooth stream coefficients -/

public section

namespace SpontaneousStochasticity.Deductions.Interior

open DivergenceFormProcess.Form Homogenization MeasureTheory Pairing Resolvent Set
open TopologicalSpace UniformRates Yaglom ZeroTraceSobolev
open scoped Distributions ENNReal Matrix.Norms.Elementwise

variable {d : ℕ}

private theorem zero_extension {Q : Set (Vec d)} (hQ : IsOpen Q)
    (v : C(closure Q, ℝ)) (hv : ∀ x : closure Q, x.1 ∉ Q → v x = 0) :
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

/-- Lemma 3.6 gives a continuous zero-trace representative of the discounted
weak solution for an ambient compact smooth load. -/
theorem exists_represents (holder : cubeHolderStmt) (hd : 2 ≤ d) (h : SmoothStream d)
    (ν : Ioi (0 : ℝ)) {a : ℝ} (ha : 0 ≤ a) (z : Vec d) {r : ℝ} (hr : 0 < r)
    (f : 𝓓((⊤ : Opens (Vec d)), ℝ)) :
    ∃ v, PathResults.represents (openCube z r) ν a h.1 f v := by
  let : NeZero d := ⟨Nat.ne_of_gt (lt_of_lt_of_le Nat.zero_lt_two hd)⟩
  let Q := openCube z r
  let μ := volume.restrict Q
  have hQ : IsOpenBoundedConvexDomain Q := killed_openCube_domain z r
  let : IsFiniteMeasure μ := hQ.isFiniteMeasure_restrict_volume
  obtain ⟨B, hB⟩ := h.2.2.1.exists_bound_of_continuous h.2.1.continuous
  have hem : Measurable (fun x : Vec d => h.1 x) := by
    refine measurable_pi_iff.mpr fun i => measurable_pi_iff.mpr fun j => ?_
    exact ((continuous_apply j).comp ((continuous_apply i).comp h.2.1.continuous)).measurable
  have hk : MemLp h.1 ∞ μ := memLp_top_of_bound
    hem.aestronglyMeasurable B (Filter.Eventually.of_forall hB)
  have hskew : ∀ᵐ x ∂μ, matTranspose (h.1 x) = -h.1 x :=
    Filter.Eventually.of_forall h.2.2.2
  have hfBound : MemLp (⇑f) ∞ μ := by
    obtain ⟨M, hM⟩ := f.hasCompactSupport.exists_bound_of_continuous f.continuous
    exact memLp_top_of_bound f.continuous.measurable.aestronglyMeasurable M
      (Filter.Eventually.of_forall hM)
  let hf : MemLp (⇑f) 2 μ := hfBound.mono_exponent (by simp)
  let F : ScalarL2 Q := hf.toLp _
  have hF : ⇑F =ᵐ[μ] f := hf.coeFn_toLp
  obtain ⟨v, hz, he, -⟩ := (holder d hd).2 z r hr h.1 hk hskew a ha F (hfBound.ae_eq hF.symm)
  obtain ⟨hc, hoff⟩ := zero_extension hQ.isOpen (v ν) (hz ν)
  obtain ⟨u, hu⟩ :=
    killed_exists_h10_lift hQ (killedSkewResolventLinear hQ ν.2 ha hk F)
  refine ⟨_, hc, hoff, u, ?_, ?_⟩
  · have hval := congrArg (fun w : ZeroTraceSobolev Q => toL2 w) hu
    change toL2 (ofH10Function u) = killedSkewResolventL2 hQ ν.2 ha hk F at hval
    rw [toL2_ofH10Function] at hval
    have hrep : ⇑(killedSkewResolventL2 hQ ν.2 ha hk F) =ᵐ[μ]
        pairingClosedMapExtension (v ν) := he ν
    rw [← hval] at hrep
    exact u.toH1Function.coeFn_toScalarL2.symm.trans hrep
  · have hw := (killedSkewResolventLinear_weak_iff hQ ν.2 ha hk hskew F _).mpr hu
    refine IsScalarForcedWeakSolution.congr_datum ((killed_weak_lift_iff hQ F u).mp hw) ?_
    filter_upwards [hF] with x hx
    rw [hx]

end SpontaneousStochasticity.Deductions.Interior
