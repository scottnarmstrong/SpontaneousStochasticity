module

public import SpontaneousStochasticity.Deductions.Current.Statements
public import SpontaneousStochasticity.Interfaces.Current
public import SpontaneousStochasticity.Interfaces.Oplimit
public import SpontaneousStochasticity.Statements.Defs.CurrentEnergy
public import SpontaneousStochasticity.Statements.Defs.DirichletTrial
public import Mathlib.Analysis.InnerProductSpace.Positive
public import Mathlib.Data.EReal.Basic
public import Mathlib.Topology.Semicontinuity.Basic
public import Homogenization.Sobolev.H1.Algebra.H10Function
import SpontaneousStochasticity.Killedgraph.Dirichlet
import SpontaneousStochasticity.CurrentResults.Interfaces.Variational
import SpontaneousStochasticity.CurrentResults.Limits.Lower
import SpontaneousStochasticity.CurrentResults.Limits.Operators
import SpontaneousStochasticity.Yaglom.Surface.Basic
import SpontaneousStochasticity.CurrentResults.Limits.Maximizing
import SpontaneousStochasticity.Current.WeakBounds
import SpontaneousStochasticity.Grad.WeakLimits
import Mathlib.Analysis.SpecificLimits.Basic
import SpontaneousStochasticity.CurrentResults.Residuals.Coordinates
import SpontaneousStochasticity.CurrentResults.Residuals.Adjoint
import Mathlib.Analysis.InnerProductSpace.Symmetric
import SpontaneousStochasticity.Smoothrate.ViscousAdjoint
public import SpontaneousStochasticity.CurrentResults.Interfaces.Variational
public import SpontaneousStochasticity.Deductions.InterfacesCurrents

/-! # Equality in the relaxation and the resolvent at every positive discount -/

public section

namespace SpontaneousStochasticity.Deductions.Relaxation

open SpontaneousStochasticity.CurrentResults Homogenization MeasureTheory Yaglom
open Interfaces.Killedgraph Interfaces.Oplimit Interfaces Interfaces.Occupation
open Filter Resolvent TopologicalSpace
open scoped ENNReal Topology

/-- Proposition 2.15(iii). Apply the graph characterization at the shifted load. -/
theorem currentsIii (hgraph : Current.graphOnPathsStmt) (hsem : killedSemigroupStmt) :
    Current.equalityOnPathsStmt := by
  intro d _ hd c hc
  obtain ⟨g, h⟩ := hsem d hd c hc
  obtain ⟨b, hb⟩ := hgraph d hd c hc
  refine ⟨⟨min g.1 b.1, lt_min g.2.1 b.2.1, (min_le_left _ _).trans g.2.2⟩, ?_⟩
  intro γ hγ P hP hg A hA L hL
  obtain ⟨B, hBA, hs, hm, hf, hsem'⟩ :=
    h γ ⟨hγ.1, hγ.2.trans (min_le_left ..)⟩ P hP A hA L hL
  obtain ⟨G, _, hsg, hmg, hfg, hG⟩ :=
    hb γ ⟨hγ.1, hγ.2.trans (min_le_right ..)⟩ P hP A hA L hL
  refine ⟨B ∩ G, fun _ hj => hBA hj.1, fun x => and_congr (hs x) (hsg x), hm.inter hmg,
    (mem_ae_iff_prob_eq_one (hm.inter hmg)).mp
      (Filter.inter_mem ((mem_ae_iff_prob_eq_one hm).mpr hf)
        ((mem_ae_iff_prob_eq_one hmg).mpr hfg)), ?_⟩
  intro j hj M lam Q H R hr u w
  let k : OmegaReg d γ := ⟨j.1, hA j.2⟩
  obtain ⟨S, hS, _, hR, _⟩ := (hsem' j hj.1 M).2.2.1 lam
  have he := Killedgraph.killedgraph_dirichlet_unique hg k M lam hr hS
  subst S
  have hres := hR (lam.1 • u + w) u
  rw [isKilledGraphResolvent, sub_add_cancel_left] at hres
  exact (hG j hj.2 M u w).trans hres

end SpontaneousStochasticity.Deductions.Relaxation
