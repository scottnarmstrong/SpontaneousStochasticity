module

public import SpontaneousStochasticity.Interfaces.Killedgraph
public import MarkovProcess.Semigroup.Resolvent

/-! # The shifted generator on the strong right difference quotient -/

public section

namespace SpontaneousStochasticity.Killedgraph

open Homogenization MarkovProcess.Semigroup MeasureTheory TopologicalSpace
open Interfaces.Killedgraph
open scoped NNReal Topology

/-- Two path orbits of the same datum coincide at every time as L² classes. -/
theorem killedgraph_orbit_unique {d : ℕ} {L : Vec d → PathLaw d} {Q : Opens (Vec d)}
    {u : ScalarL2 (Q : Set (Vec d))}
    {a b : ℝ≥0 → ScalarL2 (Q : Set (Vec d))}
    (ha : IsL2PathOrbit L Q u a) (hb : IsL2PathOrbit L Q u b) : a = b := by
  funext t
  apply Lp.ext
  filter_upwards [ha t, hb t] with x hx hy
  obtain ⟨_, hx⟩ := hx
  obtain ⟨_, hy⟩ := hy
  exact hx.trans hy.symm

/-- The limit in the path generator agrees with the L² semigroup generator. -/
theorem killedgraph_generator_iff {d : ℕ} {L : Vec d → PathLaw d} {Q : Opens (Vec d)}
    (S : StronglyContinuousContractionSemigroup (ScalarL2 (Q : Set (Vec d))))
    (hS : ∀ f, IsL2PathOrbit L Q f (fun t => S t f)) (u v : ScalarL2 (Q : Set (Vec d))) :
    HasPathGeneratorValue L Q u v ↔ ∃ hu : u ∈ S.generatorDomain, S.generator ⟨u, hu⟩ = v := by
  constructor
  · rintro ⟨orbit, horbit, hlim⟩
    rw [killedgraph_orbit_unique horbit (hS u)] at hlim
    exact ⟨S.mem_generatorDomain_of_tendsto hlim, S.generator_mk_eq hlim⟩
  · rintro ⟨hu, rfl⟩
    exact ⟨_, hS u, S.tendsto_generator' ⟨u, hu⟩⟩

/-- For any positive shift the Laplace resolvent inverts the generator graph. -/
theorem killedgraph_resolvent_iff {d : ℕ} {L : Vec d → PathLaw d} {Q : Opens (Vec d)}
    (S : StronglyContinuousContractionSemigroup (ScalarL2 (Q : Set (Vec d))))
    (hS : ∀ f, IsL2PathOrbit L Q f (fun t => S t f))
    (lam : PositiveShift) (f u : ScalarL2 (Q : Set (Vec d))) :
    isKilledGraphResolvent L Q lam f u ↔ u = S.resolvent lam f := by
  unfold isKilledGraphResolvent
  rw [killedgraph_generator_iff S hS]
  constructor
  · rintro ⟨hu, hgen⟩
    have h := S.resolvent_smul_sub_generator lam ⟨u, hu⟩
    change S.resolvent lam ((lam : ℝ) • u - S.generator ⟨u, hu⟩) = u at h
    rw [hgen, sub_sub_cancel] at h
    exact h.symm
  · rintro rfl
    have hu : S.resolvent lam f ∈ (S.generatorDomain : Set _) := by
      rw [S.generatorDomain_eq_range_resolvent lam]
      exact ⟨f, rfl⟩
    exact ⟨hu, S.generator_eq_of_resolvent_eq lam hu rfl⟩

end SpontaneousStochasticity.Killedgraph
