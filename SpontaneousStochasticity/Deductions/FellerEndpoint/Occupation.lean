module

public import SpontaneousStochasticity.Deductions.InterfacesRemarks
public import SpontaneousStochasticity.PathResults.Interfaces.Elliptic
import SpontaneousStochasticity.Stopped.Occupation
import SpontaneousStochasticity.Killedgraph.Occupation
public import SpontaneousStochasticity.Energyform.PathExhaustion
import Algsuperdiff.StochasticProcess.Common.DivergenceForm.WholeSpace.ExitMeanValueIdentificationGreen
import SpontaneousStochasticity.Energyform.CubeLimits
import SpontaneousStochasticity.Invariance.ViscousContinuity

/-! # Discounted occupations and the exhaustion by killed cubes -/

public section

namespace SpontaneousStochasticity.Deductions.FellerEndpoint

open Filter Homogenization MeasureTheory MarkovProcess Set TopologicalSpace PathResults
open DivergenceFormProcess.Form Energyform MarkovProcess.Semigroup Stopped
open scoped BoundedContinuousFunction ENNReal NNReal Topology

noncomputable section

variable {d : ℕ}

/-- The discounted occupation of a bounded continuous spatial load. -/
@[expose] def killedMean (L : Vec d → PathLaw d) (Q : Opens (Vec d))
    (lam : ℝ) (f : Vec d →ᵇ ℝ) (x : Vec d) : ℝ :=
  ∫ w, Viscous.occupationIntegral (Q : Set (Vec d)) lam f w ∂(L x).toMeasure

/-- The probability normalization gives the usual maximum-principle bound. -/
theorem killedMean_bound (L : Vec d → PathLaw d) (Q : Opens (Vec d))
    {lam : ℝ} (hlam : 0 < lam) (f : Vec d →ᵇ ℝ) (x : Vec d) :
    ‖killedMean L Q lam f x‖ ≤ ‖f‖ * lam⁻¹ := by
  unfold killedMean
  simpa only [integral_const, probReal_univ, one_smul] using
    (norm_integral_le_of_norm_le (integrable_const (μ := (L x).toMeasure) (‖f‖ * lam⁻¹))
      (Eventually.of_forall (norm_occupationIntegral_stopped_le (Q := (Q : Set (Vec d))) hlam
        (norm_nonneg f) f.norm_coe_le_norm)))

/-- The killed discounted expectation is a continuous weak Dirichlet representative
for every positive-viscosity family with the killed occupation characterization. -/
theorem killedMean_represents {γ : ℝ} (hg : 0 < γ ∧ γ ≤ (1 : ℝ) / 32)
    (k : OmegaReg d γ) (ν : Set.Ioi (0 : ℝ)) {L : Vec d → PathLaw d}
    (hL : IsViscousPathFamily hg k ν L) (M : ℕ+) {lam : ℝ} (hlam : 0 ≤ lam)
    (f : Vec d →ᵇ ℝ) :
    ∃ W : Vec d → ℝ, represents (triadicCube d M : Set (Vec d)) ν.1 lam
      (anchoredStream hg k) f W ∧
      ∀ x ∈ (triadicCube d M : Set (Vec d)), W x = killedMean L (triadicCube d M) lam f x := by
  classical
  let Q := triadicCube d M
  let g : openCube (0 : Vec d) ((3 : ℝ)^M.val) →ᵇ ℝ := f.compContinuous ⟨Subtype.val, continuous_subtype_val⟩
  obtain ⟨u, v, hz, huv, hw, hocc⟩ := (hL.2 0 ((3 : ℝ) ^ M.val) (by positivity)).2 lam hlam g
  let W (x : Vec d) := if hx : x ∈ closure (Q : Set (Vec d)) then v ⟨x, hx⟩ else 0
  have hval (x : Vec d) (hx : x ∈ closure (Q : Set (Vec d))) : W x = v ⟨x, hx⟩ := dite_eq_left hx
  have hzero (x : Vec d) (hx : x ∉ (Q : Set (Vec d))) : W x = 0 := by
    by_cases h : x ∈ closure (Q : Set (Vec d))
    · exact (hval x h).trans (hz _ hx)
    · exact dite_eq_right h
  have hcont : Continuous W := by
    have hin : ContinuousOn W (closure (Q : Set (Vec d))) := by
      refine continuousOn_iff_continuous_domRestrict.2 (v.continuous.congr ?_)
      exact fun x => (hval x x.property).symm
    have hout : ContinuousOn W (Q : Set (Vec d))ᶜ := continuousOn_const.congr (fun x hx => hzero x hx)
    have hcover : closure (Q : Set (Vec d)) ∪ (Q : Set (Vec d))ᶜ = univ :=
      eq_univ_of_forall fun x => or_iff_not_imp_right.mpr fun h => subset_closure (not_not.mp h)
    exact continuousOn_univ.mp (hcover ▸ hin.union_of_isClosed hout isClosed_closure Q.isOpen.isClosed_compl)
  refine ⟨W, ⟨hcont, hzero, u, ?_, ?_⟩, ?_⟩
  · filter_upwards [huv, ae_restrict_mem Q.isOpen.measurableSet] with x hx hxQ
    exact (hx (subset_closure hxQ)).trans (hval x _).symm
  · apply hw.congr_datum
    filter_upwards [ae_restrict_mem Q.isOpen.measurableSet] with x hx
    have hm : x ∈ openCube (0 : Vec d) ((3 : ℝ)^M.val) := hx
    rw [dite_eq_left hm]
    rfl
  · intro x hx
    rw [hval x (subset_closure hx), hocc x hx]
    unfold killedMean
    apply integral_congr_ae
    apply Eventually.of_forall
    intro w
    unfold Viscous.occupationIntegral
    apply setIntegral_congr_fun (measurableSet_Ici.inter
      (measurableSet_lt ENNReal.measurable_ofReal measurable_const))
    intro t ht
    have hmem : w t.toNNReal ∈ (Q : Set (Vec d)) :=
      ContinuousPath.mem_of_lt_exitTime _ w _ ht.2
    have hm : w t.toNNReal ∈ openCube (0 : Vec d) ((3 : ℝ)^M.val) := hmem
    dsimp only
    rw [dite_eq_left hm]
    rfl

/-- At each fixed viscosity, exhaustion by larger cubes recovers the full discounted
occupation. -/
theorem killedMean_exhaustion (L : Vec d → PathLaw d) (hL : Measurable L)
    (lam : PositiveShift) (f : Vec d →ᵇ ℝ) (x : Vec d) :
    Tendsto (fun n : ℕ => killedMean L (triadicCube d ⟨n+1, Nat.succ_pos n⟩) lam.1 f x)
      atTop (𝓝 (energyform_pathLaplace L ⊤ lam f x)) := by
  have hm := tendsto_energyform_pathLaplace_triadic L hL lam f x
  have hEq (Q : Opens (Vec d)) : killedMean L Q lam.1 f x =
      energyform_pathLaplace L Q lam f x := by
    rw [killedMean, Killedgraph.killedgraph_integral_occupation_eq_laplace Q lam.2 (L x)
      f.continuous.measurable f.norm_coe_le_norm, integral_Ici_eq_integral_Ioi]
    rfl
  simp_rw [hEq]
  refine hm.congr' ?_
  filter_upwards [eventually_subset_energyform_triadicCube (isCompact_singleton (x := x))] with n hn
  exact indicator_of_mem (hn (mem_singleton x)) _

end

end SpontaneousStochasticity.Deductions.FellerEndpoint
