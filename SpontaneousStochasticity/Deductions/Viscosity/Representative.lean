module

public import SpontaneousStochasticity.Deductions.InterfacesViscous
public import SpontaneousStochasticity.UniformRates.Interfaces.Continuity
import SpontaneousStochasticity.UniformRates.Continuity.Main
import SpontaneousStochasticity.UniformRates.Oscillation.Main
import SpontaneousStochasticity.UniformRates.LevelEnergy.Main
import SpontaneousStochasticity.Resolvent.Killed.Stream
import all SpontaneousStochasticity.Resolvent.Killed.BoundedCoefficient
import Algsuperdiff.StochasticProcess.Common.DivergenceForm.WholeSpace.ExitMeanValueIdentificationGreen

/-! # Continuous representatives for bounded loads on open cubes

The zero extension of a Dirichlet solution is determined by its square-integrable
class. This identifies the representatives for different approximating sequences.
-/

public section

namespace SpontaneousStochasticity.Deductions.Viscosity

open DivergenceFormProcess.Form Homogenization MeasureTheory Pairing PathResults Resolvent Set
open ZeroTraceSobolev UniformRates
open scoped ENNReal Matrix.Norms.Elementwise

variable {d : ℕ} {Q : Set (Vec d)} {γ a : ℝ} {ν : Ioi (0 : ℝ)} {k : CoeffField d}
  {f v : Vec d → ℝ}

theorem regularity : cubeHolderStmt := cubeHolder (oscillation levelEnergy)

theorem streamBound (hQ : IsOpenBoundedConvexDomain Q) (hg : 0 < γ ∧ γ ≤ 1/32)
    (j : OmegaReg d γ) : MemLp (anchoredStream hg j) ∞ (volume.restrict Q) := by
  have hc := killed_anchoredStream_continuous hg j
  obtain ⟨B, hB⟩ := hQ.isBoundedDomain.isBounded.isCompact_closure.exists_bound_of_continuousOn
    hc.continuousOn
  apply memLp_top_of_bound hc.aestronglyMeasurable B
  filter_upwards [ae_restrict_mem hQ.isOpen.measurableSet] with x hx
  exact hB x (subset_closure hx)

theorem loadClass (hQ : IsOpenBoundedConvexDomain Q) (hf : MemLp f ∞ (volume.restrict Q)) :
    ∃ F : ScalarL2 Q, ⇑F =ᵐ[volume.restrict Q] f := by
  let := hQ.isFiniteMeasure_restrict_volume
  have h := hf.mono_exponent (show (2 : ℝ≥0∞) ≤ ∞ from le_top)
  exact ⟨h.toLp f, h.coeFn_toLp⟩

private theorem extend_zero (hQ : IsOpen Q) (w : C(closure Q, ℝ))
    (hw : ∀ x : closure Q, x.1 ∉ Q → w x = 0) :
    Continuous (pairingClosedMapExtension w) ∧ ∀ x ∉ Q, pairingClosedMapExtension w x = 0 := by
  have hz (x : Vec d) (hx : x ∉ Q) : pairingClosedMapExtension w x = 0 := by
    by_cases hc : x ∈ closure Q
    · exact (dite_eq_left hc).trans (hw ⟨x, hc⟩ hx)
    · exact dite_eq_right hc
  have hc : ContinuousOn (pairingClosedMapExtension w) Qᶜ :=
    continuousOn_const.congr fun x hx => hz x hx
  refine ⟨continuousOn_univ.mp ?_, hz⟩
  apply ((continuousOn_pairingClosedMapExtension w).union_of_isClosed hc
    isClosed_closure hQ.isClosed_compl).mono
  intro x _
  exact or_iff_not_imp_right.mpr fun h => subset_closure (not_not.mp h)

variable [NeZero d]

/-- Every bounded measurable load has a continuous zero-trace representative. -/
theorem exists_rep (hd : 2 ≤ d) {z : Vec d} {r : ℝ} (hr : 0 < r)
    (hk : MemLp k ∞ (volume.restrict (openCube z r)))
    (hs : ∀ᵐ x ∂volume.restrict (openCube z r), matTranspose (k x) = -k x)
    (ν : Ioi (0 : ℝ)) (ha : 0 ≤ a) (hf : MemLp f ∞ (volume.restrict (openCube z r))) :
    ∃ v, represents (openCube z r) ν a k f v := by
  let hQ := killed_openCube_domain z r
  obtain ⟨F, hF⟩ := loadClass hQ hf
  obtain ⟨w, hw, he, -⟩ := (regularity d hd).2 z r hr k hk hs a ha F (hf.ae_eq hF.symm)
  obtain ⟨hc, hz⟩ := extend_zero hQ.isOpen (w ν) (hw ν)
  obtain ⟨u, hu⟩ := killed_exists_h10_lift hQ (killedSkewResolventLinear hQ ν.2 ha hk F)
  refine ⟨_, hc, hz, u, ?_, ?_⟩
  · have hval := congrArg (fun t => toL2 t) hu
    rw [toL2_ofH10Function] at hval
    exact u.toH1Function.coeFn_toScalarL2.symm.trans (hval.symm ▸
      (show ⇑(toL2 (killedSkewResolventLinear hQ ν.2 ha hk F)) =ᵐ[_] _ from he ν))
  · have h := (killedSkewResolventLinear_weak_iff hQ ν.2 ha hk hs F _).mpr hu
    refine IsScalarForcedWeakSolution.congr_datum ((killed_weak_lift_iff hQ F u).mp h) ?_
    filter_upwards [hF] with x hx
    rw [hx]

theorem class_eq (hQ : IsOpenBoundedConvexDomain Q)
    (hk : MemLp k ∞ (volume.restrict Q))
    (hs : ∀ᵐ x ∂volume.restrict Q, matTranspose (k x) = -k x)
    (ha : 0 ≤ a) {F : ScalarL2 Q} (hF : ⇑F =ᵐ[volume.restrict Q] f)
    (hv : represents Q ν a k f v) :
    ⇑(killedSkewResolventL2 hQ ν.2 ha hk F) =ᵐ[volume.restrict Q] v := by
  obtain ⟨-, -, u, he, hw⟩ := hv
  have hu : ofH10Function u = killedSkewResolventLinear hQ ν.2 ha hk F := by
    apply (killedSkewResolventLinear_weak_iff hQ ν.2 ha hk hs F _).mp
    apply (killed_weak_lift_iff hQ F u).mpr
    apply hw.congr_datum
    filter_upwards [hF] with x hx
    rw [hx]
  change ⇑(toL2 (killedSkewResolventLinear hQ ν.2 ha hk F)) =ᵐ[_] _
  rw [← hu, toL2_ofH10Function]
  exact u.toH1Function.coeFn_toScalarL2.trans he

/-- Two continuous representatives with the same load agree everywhere. -/
theorem rep_unique (hQ : IsOpenBoundedConvexDomain Q)
    (hg : 0 < γ ∧ γ ≤ 1/32) (j : OmegaReg d γ) (ha : 0 ≤ a)
    (hf : MemLp f ∞ (volume.restrict Q)) {w : Vec d → ℝ}
    (hv : represents Q ν a (anchoredStream hg j) f v)
    (hw : represents Q ν a (anchoredStream hg j) f w) : v = w := by
  obtain ⟨F, hF⟩ := loadClass hQ hf
  have h {v : Vec d → ℝ} := class_eq (ν := ν) (v := v) hQ (streamBound hQ hg j)
    (Filter.Eventually.of_forall (killed_anchoredStream_skew hg j)) ha hF
  have he := Measure.eqOn_open_of_ae_eq ((h hv).symm.trans (h hw)) hQ.isOpen
    hv.1.continuousOn hw.1.continuousOn
  funext x
  by_cases hx : x ∈ Q
  · exact he hx
  · exact (hv.2.1 x hx).trans (hw.2.1 x hx).symm

end SpontaneousStochasticity.Deductions.Viscosity
