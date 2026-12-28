module

public import SpontaneousStochasticity.Interfaces.Closed
import SpontaneousStochasticity.Closed.DyadicTails
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Support for the simultaneous closed-cube event

Dyadic intervals may start at any positive cutoff. Uniform approximation
of a family by convergent families gives convergence in the complete
closed-cube sup norm.
-/

public section

namespace SpontaneousStochasticity.Closed

open Filter Homogenization MeasureTheory Pairing Resolvent Set
open scoped ENNReal Topology

/-- The filter of positive viscosities approaching zero is proper. -/
theorem closedCube_positiveViscosity_neBot :
    (comap (Subtype.val : Ioi (0 : ℝ) → ℝ) (𝓝[>] (0 : ℝ))).NeBot := by
  apply comap_neBot
  intro t ht
  obtain ⟨x, hxt, hx⟩ := Filter.nonempty_of_mem
    (inter_mem ht (self_mem_nhdsWithin : Ioi (0 : ℝ) ∈ 𝓝[>] (0 : ℝ)))
  exact ⟨⟨x, hx⟩, hxt⟩

/-- Summable dyadic oscillations below a positive cutoff give convergence. -/
theorem closed_tendsto_of_scaled_dyadic_oscillation {X : Type*} [EMetricSpace X] [CompleteSpace X]
    (U : Ioi (0 : ℝ) → X) (s : ℕ → ℝ≥0∞) (hs : ∑' n, s n ≠ ⊤)
    (a : ℝ) (ha : 0 < a)
    (hosc : ∀ n (mu nu : Ioi (0 : ℝ)),
      (mu : ℝ) ∈ Icc (a * ((1 : ℝ) / 2) ^ (n + 1)) (a * ((1 : ℝ) / 2) ^ n) →
      (nu : ℝ) ∈ Icc (a * ((1 : ℝ) / 2) ^ (n + 1)) (a * ((1 : ℝ) / 2) ^ n) →
        edist (U mu) (U nu) ≤ s n) :
    ∃ u, Tendsto U (comap Subtype.val (𝓝[>] (0 : ℝ))) (𝓝 u) := by
  let L := comap (Subtype.val : Ioi (0 : ℝ) → ℝ) (𝓝[>] (0 : ℝ))
  let scale (nu : Ioi (0 : ℝ)) : Ioi (0 : ℝ) := ⟨a * nu, mul_pos ha nu.property⟩
  let unscale (nu : Ioi (0 : ℝ)) : Ioi (0 : ℝ) := ⟨(nu : ℝ) / a, div_pos nu.property ha⟩
  have hn : Tendsto unscale L L := by
    refine tendsto_comap_iff.mpr (tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩)
    · have hL : Tendsto (Subtype.val : Ioi (0 : ℝ) → ℝ) L (𝓝 0) :=
        (tendsto_comap : Tendsto _ L (𝓝[>] (0 : ℝ))).mono_right nhdsWithin_le_nhds
      change Tendsto (fun nu : Ioi (0 : ℝ) => (nu : ℝ) / a) L (𝓝 0)
      simpa only [zero_div] using hL.div_const a
    · exact Eventually.of_forall fun nu => (unscale nu).property
  have hm (n : ℕ) (nu : Ioi (0 : ℝ))
      (h : (nu : ℝ) ∈ Icc (((1 : ℝ) / 2) ^ (n + 1)) (((1 : ℝ) / 2) ^ n)) :
      (scale nu : ℝ) ∈ Icc (a * ((1 : ℝ) / 2) ^ (n + 1)) (a * ((1 : ℝ) / 2) ^ n) :=
    ⟨mul_le_mul_of_nonneg_left h.1 ha.le, mul_le_mul_of_nonneg_left h.2 ha.le⟩
  obtain ⟨u, hu⟩ := closed_tendsto_of_dyadic_oscillation (U ∘ scale) s hs
    (fun n mu nu hmu hnu => hosc n _ _ (hm n mu hmu) (hm n nu hnu))
  refine ⟨u, (hu.comp hn).congr (fun nu => congrArg U (Subtype.ext ?_))⟩
  change a * ((nu : ℝ) / a) = nu
  exact mul_div_cancel₀ _ ha.ne'

/-- Uniform approximation by functions with limits implies convergence in
a complete metric space. -/
theorem closed_tendsto_of_uniformApprox {ι X : Type*} [MetricSpace X] [CompleteSpace X]
    {l : Filter ι} [l.NeBot] (U : ι → X)
    (h : ∀ ε > (0 : ℝ), ∃ (V : ι → X) (v : X),
      (∀ i, dist (U i) (V i) ≤ ε) ∧ Tendsto V l (𝓝 v)) :
    ∃ u, Tendsto U l (𝓝 u) := by
  apply cauchy_map_iff_exists_tendsto.mp
  refine Metric.cauchy_iff.mpr ⟨inferInstance, fun ε hε => ?_⟩
  obtain ⟨V, v, hV, hv⟩ := h (ε / 5) (by positivity)
  have he := Metric.tendsto_nhds.mp hv (ε / 5) (by positivity)
  refine ⟨U '' {i | dist (V i) v < ε / 5}, image_mem_map he, ?_⟩
  rintro _ ⟨i, hi, rfl⟩ _ ⟨j, hj, rfl⟩
  change dist (V i) v < ε / 5 at hi
  change dist (V j) v < ε / 5 at hj
  have h₁ := dist_triangle (U i) (V i) (U j)
  have h₂ := dist_triangle (V i) v (U j)
  have h₃ := dist_triangle (U j) (V j) v
  rw [dist_comm v (U j)] at h₂
  linarith only [h₁, h₂, h₃, hV i, hV j, hi, hj, hε]

/-- View a continuous function on the cube closure as a bounded scalar L² load. -/
@[expose] noncomputable def closedCubeContinuousLoad {d : ℕ} (z : Vec d) (r : ℝ)
    (v : C(closure (openCube z r), ℝ)) : KilledBoundedLoad (openCube z r) := by
  let Q := openCube z r
  let hQ := killed_openCube_domain z r
  letI : CompactSpace (closure Q) :=
    isCompact_iff_compactSpace.mp hQ.isBoundedDomain.isBounded.isCompact_closure
  letI : IsFiniteMeasure (volume.restrict Q) := hQ.isFiniteMeasure_restrict_volume
  let L := pairingClosedMapToL2 hQ.isOpen.measurableSet v
  refine ⟨L, MemLp.of_bound (Lp.aestronglyMeasurable L) ‖v‖ ?_⟩
  classical
  filter_upwards [coeFn_pairingClosedMapToL2 hQ.isOpen.measurableSet v,
    ae_restrict_mem hQ.isOpen.measurableSet] with x hx hxQ
  rw [hx, pairingClosedMapExtension, dite_eq_left (subset_closure hxQ)]
  exact v.norm_coe_le_norm ⟨x, subset_closure hxQ⟩

/-- The continuous load agrees almost everywhere with the original function
on the open cube. -/
theorem closedCubeContinuousLoad_ae {d : ℕ} (z : Vec d) (r : ℝ)
    (v : C(closure (openCube z r), ℝ)) :
    (closedCubeContinuousLoad z r v).1 =ᵐ[volume.restrict (openCube z r)]
      pairingClosedMapExtension v := by
  let hQ := killed_openCube_domain z r
  let : CompactSpace (closure (openCube z r)) :=
    isCompact_iff_compactSpace.mp hQ.isBoundedDomain.isBounded.isCompact_closure
  let : IsFiniteMeasure (volume.restrict (openCube z r)) :=
    hQ.isFiniteMeasure_restrict_volume
  exact coeFn_pairingClosedMapToL2 hQ.isOpen.measurableSet v

end SpontaneousStochasticity.Closed
