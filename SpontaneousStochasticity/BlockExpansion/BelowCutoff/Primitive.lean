module

public import SpontaneousStochasticity.BlockExpansion.BelowCutoff.Regularity
import SpontaneousStochasticity.Blocksetup.BlockHarmonic
import SpontaneousStochasticity.Grad.AffineRealization
import SpontaneousStochasticity.Grad.AdjointField
import Algsuperdiff.StochasticProcess.Common.Regularity.Ported.LocalRepresentativeGlue
import Homogenization.Sobolev.H1.BasicLemmas

/-! # Continuous global primitives of the stationary gradients -/

public section

namespace SpontaneousStochasticity.BlockExpansion.BelowCutoff

open Homogenization MeasureTheory Filter Interfaces.Common
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section4.Support
open scoped ENNReal

variable {d : ℕ} {γ cstar R : ℝ} {P : ProbabilityMeasure (ShellSequence d)}

open Algsuperdiff.StochasticProcess.Common.Regularity.Ported

/-- A single potential giving the prescribed weak gradient in every cube. -/
@[expose] def Primitive (g : Vec d → Vec d) (v : Vec d → ℝ) : Prop :=
  ∀ (z : Vec d) (n : ℤ), ∃ w : H1Function (cube z n),
    w.toFun =ᵐ[volume.restrict (cube z n)] v ∧ w.grad =ᵐ[volume.restrict (cube z n)] g

theorem triadic_eq (d : ℕ) (N : ℕ+) :
    (triadicCube d N : Set (Vec d)) = cube 0 (N.val : ℤ) := by
  change openCube 0 ((3 : ℝ) ^ N.val) = openCube _ _
  rw [zpow_natCast]

theorem exists_container (z : Vec d) (n : ℤ) :
    ∃ N : ℕ+, cube z n ⊆ (triadicCube d N : Set (Vec d)) := by
  obtain ⟨r, hr⟩ := (Metric.isBounded_iff_subset_ball 0).mp
    (cube_domain z n).isBoundedDomain.isBounded
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (2*r) (show (1 : ℝ) < 3 by norm_num)
  let M : ℕ+ := ⟨k+1, Nat.succ_pos _⟩
  refine ⟨M, ?_⟩
  rw [triadic_eq, cube_ball 0]
  refine hr.trans (Metric.ball_subset_ball ?_)
  rw [zpow_natCast, le_div_iff₀ (by norm_num : (0 : ℝ) < 2), mul_comm]
  exact hk.le.trans (pow_le_pow_right₀ (by norm_num) (Nat.le_succ k))

theorem primitive_of_exhaustion {g : Vec d → Vec d} {v : Vec d → ℝ}
    (h : ∀ N : ℕ+, ∃ w : H1Function (triadicCube d N),
      w.toFun =ᵐ[volume.restrict (triadicCube d N)] v ∧
      w.grad =ᵐ[volume.restrict (triadicCube d N)] g) : Primitive g v := by
  intro z n
  obtain ⟨N, hN⟩ := exists_container z n
  obtain ⟨w, hw, hg⟩ := h N
  exact ⟨w.restrict (cube_domain z n).isOpen hN,
    ae_restrict_of_ae_restrict_of_subset hN hw, ae_restrict_of_ae_restrict_of_subset hN hg⟩

theorem primitive_pinned {hP : ShellLaw d γ cstar P} {ν : Set.Ioi (0 : ℝ)}
    {r : ℤ} {adj : Bool} {e : Vec d} {v : ShellSequence d → Vec d → ℝ}
    (h : Pinned hP ν r adj e v) :
    ∀ᵐ ω ∂P.toMeasure, Continuous (v ω) ∧ Primitive (gradient hP ν r adj e ω) (v ω) := by
  filter_upwards [h.2.2] with ω hw
  refine ⟨hw.1, primitive_of_exhaustion fun N => ?_⟩
  obtain ⟨w, hu, hg, _⟩ := hw.2.2 N
  exact ⟨w, hu, hg⟩

theorem signed_stationary (hP : ShellLaw d γ cstar P) (r : ℤ) (adj : Bool) :
    Blocks.IsStationarySkewField P (signedSkew r adj) (Real.sqrt d * (3 : ℝ) ^ r) := by
  have h := Blocks.retainedShellSum_cutoff_isStationarySkewField hP r
  cases adj
  · exact h
  · exact Grad.stationarySkewField_neg h

/-- Almost surely every primitive of the realized gradient solves the signed equation. -/
theorem harmonic (hs : stationaryGradientsStmt) (hP : ShellLaw d γ cstar P)
    (ν : Set.Ioi (0 : ℝ)) (r : ℤ) (adj : Bool) (e : Vec d) :
    ∀ᵐ ω ∂P.toMeasure, ∀ (z : Vec d) (j : ℤ) (w : H1Function (cube z j)),
      w.grad =ᵐ[volume.restrict (cube z j)] gradient hP ν r adj e ω →
      IsDivFormWeakSolutionOn (coeff ν r adj ω) (cube z j) w 0 := by
  have hF := ((hs d γ cstar P hP r ν adj).2 e).1
  filter_upwards [Blocksetup.blocksetup_ae_harmonic_potential hP (signed_stationary hP r adj)
    ν e _ hF] with ω hw
  exact fun z j => (hw z j).2

private theorem raw_primitive (hs : stationaryGradientsStmt) (hP : ShellLaw d γ cstar P)
    (ν : Set.Ioi (0 : ℝ)) (r : ℤ) (adj : Bool) (e : Vec d) :
    ∀ᵐ ω ∂P.toMeasure, ∃ v, Primitive (gradient hP ν r adj e ω) v := by
  have hF := ((hs d γ cstar P hP r ν adj).2 e).1
  filter_upwards [Grad.ae_stationary_gradient_harmonic hP (signed_stationary hP r adj)
    ν e _ hF] with ω hw
  obtain ⟨v, hv⟩ := hw
  refine ⟨v, primitive_of_exhaustion fun N => ?_⟩
  exact ⟨⟨v, gradient hP ν r adj e ω, (hv N).1, (hv N).2.1, (hv N).2.2.1⟩,
    EventuallyEq.rfl, EventuallyEq.rfl⟩

private theorem glue {r : ℤ} {v : Vec d → ℝ}
    (h : ∀ i : ℕ, ∃ u : Vec d → ℝ, ContinuousOn u (cube (TopologicalSpace.denseSeq (Vec d) i) r) ∧
      u =ᵐ[volume.restrict (cube (TopologicalSpace.denseSeq (Vec d) i) r)] v) :
    ∃ w, Continuous w ∧ w =ᵐ[volume] v := by
  suffices ∃ w, ContinuousOn w Set.univ ∧ w =ᵐ[volume.restrict Set.univ] v by
    simpa only [continuousOn_univ, Measure.restrict_univ] using this
  apply exists_continuousOn_representative_of_local isOpen_univ
  intro x _
  obtain ⟨i, hi⟩ := (TopologicalSpace.denseRange_denseSeq (Vec d)).exists_dist_lt
    x (show (0 : ℝ) < (3 : ℝ)^r / 2 by positivity)
  have hx : x ∈ cube (TopologicalSpace.denseSeq (Vec d) i) r := by
    rw [cube_ball, Metric.mem_ball]
    exact hi
  obtain ⟨t, ht, hsub⟩ := Metric.isOpen_iff.mp (cube_domain _ _).isOpen x hx
  obtain ⟨u, hu, hv⟩ := h i
  have hs := (euclideanBall_subset_metricBall (x₀ := x) ht).trans hsub
  exact ⟨t, ht, Set.subset_univ _, u, hu.mono hs, ae_restrict_of_ae_restrict_of_subset hs hv⟩

/-- A countable cover suffices to obtain one continuous version everywhere in space. -/
theorem continuous_primitive (hs : stationaryGradientsStmt) (hP : ShellLaw d γ cstar P)
    (ν : Set.Ioi (0 : ℝ)) (r : ℤ) (adj : Bool) (e : Vec d) {b : ℝ}
    (h : ∀ z : Vec d, ∀ᵐ ω ∂P.toMeasure, ∃ X, Interior R b ν r z X ω) :
    ∀ᵐ ω ∂P.toMeasure, ∃ v, Continuous v ∧ Primitive (gradient hP ν r adj e ω) v := by
  filter_upwards [raw_primitive hs hP ν r adj e, harmonic hs hP ν r adj e,
    ae_all_iff.mpr (fun i : ℕ => h (TopologicalSpace.denseSeq (Vec d) i))] with ω hv ha hi
  obtain ⟨v, hv⟩ := hv
  have hl (i : ℕ) : let z := TopologicalSpace.denseSeq (Vec d) i
                    ∃ u, ContinuousOn u (cube z (r-1)) ∧ u =ᵐ[volume.restrict (cube z (r-1))] v := by
    intro z
    obtain ⟨X, hX⟩ := hi i
    obtain ⟨w, hw, hg⟩ := hv z r
    obtain ⟨u, hu, hc, _⟩ := (hX adj w (ha _ _ w hg)).1
    exact ⟨u, hc, hu.trans (ae_restrict_of_ae_restrict_of_subset (cube_mono z (by omega)) hw)⟩
  obtain ⟨w, hc, he⟩ := glue hl
  refine ⟨w, hc, fun z j => ?_⟩
  obtain ⟨u, hu, hg⟩ := hv z j
  exact ⟨u, hu.trans (ae_restrict_of_ae he.symm), hg⟩

end SpontaneousStochasticity.BlockExpansion.BelowCutoff
