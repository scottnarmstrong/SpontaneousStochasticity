module

public import SpontaneousStochasticity.Deductions.Commutator.Main
public import SpontaneousStochasticity.Deductions.FellerEndpoint.Local
import SpontaneousStochasticity.Deductions.FellerEndpoint.Rigidity
public import SpontaneousStochasticity.Deductions.Pairing.Multiplier
import SpontaneousStochasticity.Deductions.FellerEndpoint.Current
import SpontaneousStochasticity.DomainTheorem.ConnectedConstancy
import SpontaneousStochasticity.CurrentResults.Defects.Physical
import SpontaneousStochasticity.DomainTheorem.LocalFlux
import SpontaneousStochasticity.Energyform.CubeLimits
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.Topology.LocallyConstant.Basic

/-! # Constancy on connected open sets and vanishing of the generator -/

public section

namespace SpontaneousStochasticity.Deductions.FellerEndpoint

open CurrentResults Endpoint Filter Homogenization MeasureTheory TopologicalSpace Set Yaglom
open Interfaces.Domain Deductions.Pairing
open scoped Distributions ENNReal NNReal Topology ZeroAtInfty

variable {d : ℕ} {γ : ℝ}

/-- Every point of an open set has a small connected open neighborhood in
one of the bounded cubes. -/
theorem local_ball (U : Opens (Vec d)) (x : Vec d) (hx : x ∈ U) :
    ∃ (M : ℕ+) (V : Opens (Vec d)), x ∈ V ∧ V ≤ U ∧ V ≤ triadicCube d M ∧
      IsConnected (V : Set (Vec d)) := by
  obtain ⟨n, hn⟩ := (Energyform.eventually_subset_energyform_triadicCube (isCompact_singleton (x := x))).exists
  let M : ℕ+ := ⟨n+1, Nat.succ_pos n⟩
  let G := triadicCube d M
  have hxG : x ∈ G := hn (mem_singleton x)
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp (U.isOpen.inter G.isOpen) x ⟨hx, hxG⟩
  let V : Opens (Vec d) := ⟨Metric.ball x r, Metric.isOpen_ball⟩
  exact ⟨M, V, Metric.mem_ball_self hr, hball.trans inter_subset_left,
    hball.trans inter_subset_right, (convex_ball _ _).isConnected ⟨x, Metric.mem_ball_self hr⟩⟩

/-- The endpoint implications follow from local approximations on all the
bounded cubes. The same cube estimates also identify the generator on
every open region on which the potential is constant. -/
theorem endpoint_of_local_approximations [NeZero d] (hd : 2 ≤ d) (hc : cellTestsStmt)
    (hstream : StreamBounds) (h10 : type_of% (@Commutator.exists_endpoint_commutator_sum))
    (hg : 0 < γ ∧ γ ≤ (1 : ℝ) / 32) (s : OmegaReg d γ)
    {ν : ℕ → PosReal} (hν : Tendsto (fun n => (ν n).1) atTop (𝓝 0))
    (u v : C₀(Vec d, ℝ)) (T : ℕ+ → ℝ) (A : ℝ) (hA : 0 ≤ A)
    (K : ℕ+ → ℕ → ℝ) (B : ℝ → ℝ) (hK : ∀ M i, 1 ≤ K M i ∧ K M i ≤ T M)
    (hb : ∀ M i, GradientBounds hg s (ν i) M (K M i) (5 * γ / 4) A B)
    (hdata : ∀ M : ℕ+, ∃ (f₂ u₂ : ScalarL2 (triadicCube d M : Set (Vec d))),
      (⇑f₂ =ᵐ[volume.restrict (triadicCube d M : Set (Vec d))] fun x => u x - v x) ∧
      (⇑u₂ =ᵐ[volume.restrict (triadicCube d M : Set (Vec d))] ⇑u) ∧
      Nonempty (LocalApproximation hg s (triadicCube d M) ν f₂ u₂)) :
    (LocalEndpoint γ ⊤ (⇑u) ↔ u = 0) ∧ (MemLocalSobolev (1 - γ / 2) ⊤ (⇑u) ↔ u = 0) ∧
      ∀ U : Opens (Vec d), IsConnected (U : Set (Vec d)) →
        let constant := ∃ a : ℝ, ∀ x ∈ U, u x = a
        (LocalEndpoint γ U (⇑u) ↔ constant) ∧
        (MemLocalSobolev (1 - γ / 2) U (⇑u) ↔ constant) ∧
        (constant → ∀ x ∈ U, v x = 0) := by
  let a := 5 * γ / 4
  have ha : 0 < a := by dsimp [a]; linarith [hg.1]
  have ha' : a ≤ 1 / 2 := by dsimp [a]; linarith [hg.2]
  have hconst (U : Opens (Vec d)) (hU : IsConnected (U : Set (Vec d)))
      (hu : LocalEndpoint γ U (⇑u)) : ∃ c : ℝ, ∀ x ∈ U, u x = c := by
    have hl : IsLocallyConstant (fun x : (U : Set (Vec d)) => u x.1) := by
      apply (IsLocallyConstant.iff_eventually_eq _).mpr
      intro x
      obtain ⟨M, V, hxV, hVU, hVG, hV⟩ := local_ball U x.1 x.2
      obtain ⟨f₂, u₂, _, hu₂, ⟨h⟩⟩ := hdata M
      have huV : (⇑u₂ : Vec d → ℝ) =ᵐ[volume.restrict (V : Set (Vec d))] ⇑u :=
        ae_mono (Measure.restrict_mono hVG le_rfl) hu₂
      have hmem := logarithmic_restrict_ae hVU hu (Filter.EventuallyEq.symm huV)
      have hgrad := local_rigidity hd hc hstream h10 hg s M hν h a (T M) A ha ha' hA
        (K M) B (hK M) (hb M) hVG hmem
      obtain ⟨c, hc⟩ := DomainTheorem.domain_ae_const_of_zero_distributional_gradient hV
        (⇑u₂) ((Lp.memLp u₂).mono_measure (Measure.restrict_mono hVG le_rfl)) hgrad
      have heAE : ∀ᵐ y ∂volume.restrict (V : Set (Vec d)), u y = c := by
        filter_upwards [huV, hc] with y hy hyc
        exact hy.symm.trans hyc
      have he := Measure.eqOn_open_of_ae_eq heAE V.isOpen
        u.continuous.continuousOn continuousOn_const
      filter_upwards [(V.isOpen.preimage continuous_subtype_val).mem_nhds hxV] with y hy
      exact (he hy).trans (he hxV).symm
    obtain ⟨x, hx⟩ := hU.nonempty
    let x₀ : (U : Set (Vec d)) := ⟨x, hx⟩
    let : PreconnectedSpace (U : Set (Vec d)) := Subtype.preconnectedSpace hU.isPreconnected
    exact ⟨u x, fun y hy => hl.apply_eq_of_isPreconnected isPreconnected_univ
      (mem_univ (⟨y, hy⟩ : (U : Set (Vec d)))) (mem_univ x₀)⟩
  obtain ⟨hglob, hglob', hloc⟩ := endpoint_equivalences u hconst
  refine ⟨hglob, hglob', fun U hU => ⟨(hloc U hU).1, (hloc U hU).2, ?_⟩⟩
  rintro ⟨c, hcst⟩ x hx
  obtain ⟨M, V, hxV, hVU, hVG, _⟩ := local_ball U x hx
  let G := triadicCube d M
  have hG := CurrentResults.Defects.cube_domain d M
  have hne : (G : Set (Vec d)).Nonempty := ⟨x, hVG hxV⟩
  obtain ⟨f₂, u₂, hf₂, hu₂, ⟨h⟩⟩ := hdata M
  let v₂ := u₂ - f₂
  have huV : ∀ᵐ y ∂volume.restrict (V : Set (Vec d)), u₂ y = c := by
    filter_upwards [ae_mono (Measure.restrict_mono hVG le_rfl) hu₂,
      ae_restrict_mem V.isOpen.measurableSet] with y hy hyV
    exact hy.trans (hcst y (hVU hyV))
  have hbound := local_gradient_bound hg s hG h
  have hdiv := local_current_divergence hstream hg s hG hne ν hν f₂ u₂ h.w h.converge
    h.R h.R_nonneg h.value_bound h.energy_bound h.J h.current_eq h.source_eq h.C h.gradient_bound hbound
  have hz := DomainTheorem.domain_local_generator_eq_zero hVG (theta := 3 * γ / 4)
    (v := v₂) huV (sub_sub_cancel u₂ f₂).symm hdiv
  have hv : (⇑v₂ : Vec d → ℝ) =ᵐ[volume.restrict (G : Set (Vec d))] ⇑v := by
    filter_upwards [Lp.coeFn_sub u₂ f₂, hu₂, hf₂] with y hy hyu hyf
    rw [hy, Pi.sub_apply, hyu, hyf]
    ring
  have he : ∀ᵐ y ∂volume.restrict (V : Set (Vec d)), v y = 0 := by
    filter_upwards [ae_mono (Measure.restrict_mono hVG le_rfl) hv, hz] with y hy hyz
    exact hy.symm.trans hyz
  exact Measure.eqOn_open_of_ae_eq he V.isOpen v.continuous.continuousOn continuousOn_const hxV

end SpontaneousStochasticity.Deductions.FellerEndpoint
