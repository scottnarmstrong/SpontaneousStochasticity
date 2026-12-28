module

public import SpontaneousStochasticity.Interfaces.Lpselect
import Mathlib.Topology.MetricSpace.Bounded

/-! # Data on a cube and on its closure -/

public section

namespace SpontaneousStochasticity.LimitSelection

open Filter Homogenization MeasureTheory Resolvent Set Topology
open scoped BoundedContinuousFunction ENNReal ZeroAtInfty

variable {d : ℕ} (z : Vec d) (r : ℝ)

private theorem selectionCubeDatum_memLp (f : openCube z r →ᵇ ℝ) (p : ℝ≥0∞) :
    MemLp (Viscous.extendCubeDatum (openCube z r) f) p (volume.restrict (openCube z r)) := by
  let : IsFiniteMeasure (volume.restrict (openCube z r)) :=
    (killed_openCube_domain z r).isFiniteMeasure_restrict_volume
  refine MemLp.of_bound (Viscous.measurable_extendCubeDatum z r f).aestronglyMeasurable ‖f‖
    (Eventually.of_forall fun x => ?_)
  simpa only [Real.norm_eq_abs] using Viscous.abs_extendCubeDatum_le_norm z r f x

/-- The bounded load class of a continuous bounded function on the cube. -/
noncomputable def selectionCubeLoad (f : openCube z r →ᵇ ℝ) :
    KilledBoundedLoad (openCube z r) :=
  ⟨(selectionCubeDatum_memLp z r f 2).toLp _, (selectionCubeDatum_memLp z r f ∞).ae_eq
    (selectionCubeDatum_memLp z r f 2).coeFn_toLp.symm⟩

theorem selectionCubeLoad_ae (f : openCube z r →ᵇ ℝ) :
    (selectionCubeLoad z r f).1 =ᵐ[volume.restrict (openCube z r)]
      Viscous.extendCubeDatum (openCube z r) f := by
  unfold selectionCubeLoad
  exact (selectionCubeDatum_memLp z r f 2).coeFn_toLp

/-- A continuous zero-boundary function on a closed cube restricts to C₀ on the open cube. -/
@[expose] noncomputable def selectionRestrictZero (v : C(closure (openCube z r), ℝ))
    (hv : ∀ x : closure (openCube z r), (x : Vec d) ∉ openCube z r → v x = 0) :
    C₀(openCube z r, ℝ) := by
  let Q := openCube z r
  letI : CompactSpace (closure Q) := isCompact_iff_compactSpace.mp
    (killed_openCube_domain z r).isBoundedDomain.isBounded.isCompact_closure
  let f : C(Q, ℝ) := v.comp ⟨fun x => ⟨x.1, subset_closure x.2⟩,
    continuous_subtype_val.subtype_mk _⟩
  refine ⟨f, Metric.tendsto_nhds.mpr fun ε hε => ?_⟩
  let E : Set (closure Q) := {x | ε ≤ ‖v x‖}
  have hE : IsCompact E := (isClosed_le continuous_const v.continuous.norm).isCompact
  let S : Set (Vec d) := Subtype.val '' E
  have hS : IsCompact S := hE.image continuous_subtype_val
  have hSQ : S ⊆ Q := by
    rintro _ ⟨x, hx, rfl⟩
    by_contra hn
    have h := hx
    change ε ≤ ‖v x‖ at h
    rw [hv x hn, norm_zero] at h
    exact hε.not_ge h
  have hc : IsCompact ((Subtype.val : Q → Vec d) ⁻¹' S) := by
    apply IsInducing.isCompact_iff (f := (Subtype.val : Q → Vec d)) IsInducing.subtypeVal |>.mpr
    rwa [image_preimage_eq_of_subset (by simpa only [Subtype.range_coe] using hSQ)]
  filter_upwards [hc.compl_mem_cocompact] with x hx
  rw [dist_zero_right]
  refine lt_of_not_ge fun h => hx ?_
  exact ⟨⟨x, subset_closure x.2⟩, h, rfl⟩

end SpontaneousStochasticity.LimitSelection
