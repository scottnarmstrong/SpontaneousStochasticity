module

public import SpontaneousStochasticity.Deductions.InterfacesRemarks
import SpontaneousStochasticity.DomainTheorem.LocalSobolev
import SpontaneousStochasticity.DomainTheorem.ConnectedConstancy
import Mathlib.MeasureTheory.Measure.OpenPos

/-! # Local constancy and the two Sobolev endpoint conditions -/

public section

namespace SpontaneousStochasticity.Deductions.FellerEndpoint

open Filter Homogenization MeasureTheory Set TopologicalSpace
open scoped Distributions ENNReal Topology ZeroAtInfty

variable {d : ℕ} {γ : ℝ} {U : Opens (Vec d)}

/-- The ordinary endpoint entails the logarithmically weakened condition. -/
theorem logarithmic_of_sobolev {u : Vec d → ℝ}
    (h : MemLocalSobolev (1 - γ / 2) U u) : LocalEndpoint γ U u :=
  fun ξ => Endpoint.MemLocalSobolev.exists_cutoff_memLogarithmicEndpoint h ξ

/-- Local logarithmic membership depends only on the representative on the
given open set, and can be restricted to a smaller open set. -/
theorem logarithmic_restrict_ae {u w : Vec d → ℝ} {V : Opens (Vec d)}
    (hVU : V ≤ U) (hu : LocalEndpoint γ U u)
    (he : u =ᵐ[volume.restrict (V : Set (Vec d))] w) : LocalEndpoint γ V w := by
  intro ξ
  let ξU : 𝓓(U, ℝ) := ⟨ξ, ξ.contDiff, ξ.hasCompactSupport, ξ.tsupport_subset.trans hVU⟩
  obtain ⟨z, hz, hzlog⟩ := hu ξU
  have he' := (ae_restrict_iff' V.isOpen.measurableSet).mp he
  have heE := (PiLp.volume_preserving_ofLp (Fin d)).quasiMeasurePreserving.ae_eq_comp
    (show (fun x => ξ x * u x) =ᵐ[volume] (fun x => ξ x * w x) from by
      filter_upwards [he'] with x hx
      by_cases h : x ∈ V
      · rw [hx h]
      · have hz0 : ξ x = 0 := ξ.zero_on_compl h
        rw [hz0, zero_mul, zero_mul])
  refine ⟨z, ?_, hzlog⟩
  filter_upwards [hz, heE] with x hx hy
  exact hx.trans (congrArg Complex.ofReal hy)

/-- A function constant on an open set satisfies the ordinary endpoint there. -/
theorem sobolev_of_constant {u : Vec d → ℝ} (a : ℝ)
    (h : ∀ x ∈ U, u x = a) : MemLocalSobolev (1 - γ / 2) U u :=
  DomainTheorem.domain_memLocalSobolev_of_smooth _ contDiffOn_const
    (ae_restrict_of_forall_mem U.isOpen.measurableSet h)

/-- A continuous function with vanishing distributional gradient on a connected
open set of finite measure is constant there. -/
theorem constant_of_gradient (u : Vec d → ℝ) (hu : Continuous u)
    (hU : IsConnected (U : Set (Vec d)))
    (hm : MemLp u 2 (volume.restrict (U : Set (Vec d))))
    (hgrad : ∀ ψ : 𝓓(U, EuclideanSpace ℝ (Fin d)),
      (∫ x in (U : Set (Vec d)), u x *
          (∑ i, (fderiv ℝ (⇑ψ) x (basisVec i)) i)) = 0) :
    ∃ a : ℝ, ∀ x ∈ U, u x = a := by
  obtain ⟨a, ha⟩ :=
    DomainTheorem.domain_ae_const_of_zero_distributional_gradient hU u hm hgrad
  exact ⟨a, Measure.eqOn_open_of_ae_eq ha U.isOpen hu.continuousOn continuousOn_const⟩

/-- A constant function vanishing at infinity on positive-dimensional space is zero. -/
theorem zero_of_global_constant [NeZero d] (u : C₀(Vec d, ℝ)) (a : ℝ)
    (h : ∀ x, u x = a) : u = 0 := by
  let : Nonempty (Fin d) := ⟨⟨0, Nat.pos_of_ne_zero (NeZero.ne d)⟩⟩
  have hc : (u : Vec d → ℝ) = fun _ => a := funext h
  have hz := zero_at_infty u
  rw [hc] at hz
  have ha : a = 0 := tendsto_nhds_unique
    (tendsto_const_nhds : Tendsto (fun _ : Vec d => a) (cocompact (Vec d)) (𝓝 a)) hz
  ext x
  exact (h x).trans ha

/-- The two whole-space assertions follow from the corresponding local constancy
implication and the zero-at-infinity property. -/
theorem endpoint_equivalences [NeZero d] (u : C₀(Vec d, ℝ))
    (hconst : ∀ U : Opens (Vec d), IsConnected (U : Set (Vec d)) →
      LocalEndpoint γ U (⇑u) → ∃ a : ℝ, ∀ x ∈ U, u x = a) :
    (LocalEndpoint γ ⊤ (⇑u) ↔ u = 0) ∧
      (MemLocalSobolev (1 - γ / 2) ⊤ (⇑u) ↔ u = 0) ∧
      ∀ U : Opens (Vec d), IsConnected (U : Set (Vec d)) →
        (LocalEndpoint γ U (⇑u) ↔ ∃ a : ℝ, ∀ x ∈ U, u x = a) ∧
        (MemLocalSobolev (1 - γ / 2) U (⇑u) ↔ ∃ a : ℝ, ∀ x ∈ U, u x = a) := by
  have hzero (h : LocalEndpoint γ ⊤ (⇑u)) : u = 0 := by
    obtain ⟨a, ha⟩ := hconst ⊤ (by simpa using
      (isConnected_univ : IsConnected (univ : Set (Vec d)))) h
    exact zero_of_global_constant u a fun x => ha x (by simp)
  have hz (h : u = 0) : MemLocalSobolev (1 - γ / 2) ⊤ (⇑u) := by
    subst u
    exact sobolev_of_constant 0 fun _ _ => rfl
  refine ⟨⟨hzero, fun hu => logarithmic_of_sobolev (hz hu)⟩,
    ⟨fun h => hzero (logarithmic_of_sobolev h), hz⟩, ?_⟩
  intro U hU
  refine ⟨⟨hconst U hU, ?_⟩, ⟨fun h => hconst U hU (logarithmic_of_sobolev h), ?_⟩⟩
  · rintro ⟨a, ha⟩
    exact logarithmic_of_sobolev (sobolev_of_constant a ha)
  · rintro ⟨a, ha⟩
    exact sobolev_of_constant a ha

end SpontaneousStochasticity.Deductions.FellerEndpoint
