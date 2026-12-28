module

public import SpontaneousStochasticity.Interfaces.Current
public import SpontaneousStochasticity.Interfaces.Oplimit
public import SpontaneousStochasticity.Statements.Defs.CurrentEnergy
public import SpontaneousStochasticity.Statements.Defs.DirichletTrial
public import Mathlib.Analysis.InnerProductSpace.Positive
public import Mathlib.Data.EReal.Basic
public import Mathlib.Topology.Semicontinuity.Basic
public import Homogenization.Sobolev.H1.Algebra.H10Function
import SpontaneousStochasticity.Interfaces.Current
import SpontaneousStochasticity.Interfaces.Oplimit
import SpontaneousStochasticity.Statements.Defs.CurrentEnergy
import SpontaneousStochasticity.Statements.Defs.DirichletTrial
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Data.EReal.Basic
import Mathlib.Topology.Semicontinuity.Basic
import Homogenization.Sobolev.H1.Algebra.H10Function
import Mathlib.Topology.Instances.EReal.Lemmas
import SpontaneousStochasticity.Statements.Defs.CurrentRelaxation
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Analysis.InnerProductSpace.Rayleigh
import Mathlib.Analysis.Analytic.Binomial
import SpontaneousStochasticity.Current.TrialForm
import Homogenization.Ambient.CoefficientFieldHilbert
import Mathlib.Analysis.Normed.Operator.BanachSteinhaus

/-! # Bounded form masses for weakly convergent trials -/

public section

namespace SpontaneousStochasticity.Current

open Filter Homogenization MeasureTheory TopologicalSpace
open scoped ENNReal Topology

/-- Weak convergence against all loads yields a uniform norm bound. -/
theorem current_weak_norm_bounded {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (u : ℕ → H) (v : H)
    (hu : ∀ F, Tendsto (fun n => inner ℝ F (u n)) atTop (𝓝 (inner ℝ F v))) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ n, ‖u n‖ ≤ B := by
  let L (n : ℕ) := innerSL ℝ (u n)
  have hpoint (f : H) : BddAbove (Set.range fun n => ‖L n f‖) := by
    have h : Tendsto (fun n => ‖L n f‖) atTop (𝓝 ‖inner ℝ f v‖) := by
      exact ((hu f).norm).congr fun n => congrArg norm (real_inner_comm (u n) f)
    exact h.bddAbove_range
  obtain ⟨B, hB⟩ := banach_steinhaus (g := L) (fun f => by
    obtain ⟨C, hC⟩ := hpoint f
    exact ⟨C, fun n => hC (Set.mem_range_self n)⟩)
  refine ⟨max B 0, le_max_right .., fun n => ?_⟩
  have hn := hB n
  change ‖innerSL ℝ (u n)‖ ≤ B at hn
  simpa only [innerSL_apply_norm] using hn.trans (le_max_left ..)

end SpontaneousStochasticity.Current
