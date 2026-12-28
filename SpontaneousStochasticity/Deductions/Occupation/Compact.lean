module

import Mathlib.Topology.ContinuousMap.Bounded.Normed
import Mathlib.MeasureTheory.Measure.OpenPos
public import SpontaneousStochasticity.Pairing.ClosedMapL2
import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
import Mathlib.Topology.Sequences
import Mathlib.Tactic.Linarith

/-! # Compactness and small volumes for Proposition 2.9 -/

public section

namespace SpontaneousStochasticity.Deductions.Occupation

open MeasureTheory Filter Set
open scoped ENNReal Topology BoundedContinuousFunction

variable {X : Type*} [MetricSpace X]

/-- Uniform approximation by relatively compact families preserves relative compactness. -/
theorem compact_of_approx [CompleteSpace X] {A : Set X}
    (h : ∀ ε : ℝ, 0 < ε → ∃ B : Set X, IsCompact (closure B) ∧
      ∀ f ∈ A, ∃ g ∈ B, dist f g ≤ ε) : IsCompact (closure A) := by
  apply TotallyBounded.isCompact_of_isClosed _ isClosed_closure
  apply TotallyBounded.closure
  rw [Metric.totallyBounded_iff]
  intro ε hε
  obtain ⟨B, hB, hab⟩ := h (ε / 2) (half_pos hε)
  obtain ⟨s, hs, hcov⟩ := Metric.totallyBounded_iff.mp hB.totallyBounded _ (half_pos hε)
  refine ⟨s, hs, fun f hf => ?_⟩
  obtain ⟨g, hg, hfg⟩ := hab f hf
  obtain ⟨y, hy, hgy⟩ := mem_iUnion₂.mp (hcov (subset_closure hg))
  exact mem_iUnion₂.mpr ⟨y, hy, (dist_triangle f g y).trans_lt
    (by linarith [Metric.mem_ball.mp hgy])⟩

open Homogenization Pairing

/-- Arzelà–Ascoli on a closed cube for a common pointwise modulus. -/
theorem compact_range {Y : Type*} [MetricSpace Y] [CompactSpace Y]
    {ι : Type*} (v : ι → C(Y, ℝ)) (hb : ∀ i x, |v i x| ≤ 1)
    (he : ∀ x : Y, ∀ ε : ℝ, 0 < ε →
      ∀ᶠ y in 𝓝 x, ∀ i, |v i x - v i y| < ε) :
    IsCompact (closure (range v)) := by
  let B := range (fun i => BoundedContinuousFunction.mkOfCompact (v i))
  have hc : IsCompact (closure B) := by
    apply BoundedContinuousFunction.arzela_ascoli isCompact_Icc B
      (s := Icc (-1 : ℝ) 1)
    · rintro _ x ⟨i, rfl⟩
      exact abs_le.mp (hb i x)
    · intro x
      refine Metric.equicontinuousAt_iff_right.mpr fun ε hε => ?_
      filter_upwards [he x ε hε] with y hy
      rintro ⟨_, i, rfl⟩
      exact (Real.dist_eq _ _).trans_lt (hy i)
  have hc' : Continuous (fun f : Y →ᵇ ℝ => f.toContinuousMap) :=
    (show Isometry (fun f : Y →ᵇ ℝ => f.toContinuousMap) from isometry_iff_dist_eq.mpr
      fun f g => BoundedContinuousFunction.dist_toContinuousMap f g).continuous
  apply (hc.image hc').of_isClosed_subset isClosed_closure
  apply closure_minimal _ (hc.image hc').isClosed
  rintro _ ⟨i, rfl⟩
  exact ⟨_, subset_closure (show BoundedContinuousFunction.mkOfCompact (v i) ∈ B from
    ⟨i, rfl⟩), rfl⟩

variable {d : ℕ} {Q : Set (Vec d)} [CompactSpace (closure Q)]
  [IsFiniteMeasure (volume.restrict Q)]

private theorem unique_extension (ho : IsOpen Q) :
    Function.Injective (pairingClosedMapToL2 (E := ℝ) ho.measurableSet) := by
  intro v w h
  have he : pairingClosedMapExtension v =ᵐ[volume.restrict Q] pairingClosedMapExtension w := by
    refine (coeFn_pairingClosedMapToL2 ho.measurableSet v).symm.trans ?_
    rw [h]
    exact coeFn_pairingClosedMapToL2 ho.measurableSet w
  have hv := continuousOn_pairingClosedMapExtension v
  have hw := continuousOn_pairingClosedMapExtension w
  have heQ := Measure.eqOn_open_of_ae_eq he ho (hv.mono subset_closure) (hw.mono subset_closure)
  ext x
  have hx := heQ.of_subset_closure hv hw subset_closure Subset.rfl x.2
  simpa only [pairingClosedMapExtension, dite_eq_left x.2] using hx

/-- A nonzero uniform cluster point would have positive squared mass on the open cube. -/
theorem small_cube (ho : IsOpen Q) {ι : Type*} (v : ι → C(closure Q, ℝ))
    (hc : IsCompact (closure (range v))) {ε : ℝ} (he : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ i, ‖pairingClosedMapToL2 ho.measurableSet (v i)‖ ^ 2 ≤ δ →
      ‖v i‖ < ε := by
  by_contra! h
  choose i hi hl using fun n : ℕ => h (1 / ((n : ℝ) + 1)) (by positivity)
  obtain ⟨u, _, n, hn, hu⟩ := hc.tendsto_subseq
    (fun k => subset_closure (mem_range_self (f := v) (i k)))
  let T := pairingClosedMapToL2 (E := ℝ) ho.measurableSet
  have hb : ‖T u‖ ^ 2 ≤ 0 := le_of_tendsto_of_tendsto'
    (((T.continuous.tendsto u).comp hu).norm.pow 2)
    (tendsto_one_div_add_atTop_nhds_zero_nat.comp hn.tendsto_atTop) (fun k => hi (n k))
  have hz : u = 0 := unique_extension ho
    ((norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hb (sq_nonneg _)))).trans (map_zero T).symm)
  have hlarge := ge_of_tendsto hu.norm (Eventually.of_forall fun k => hl (n k))
  exact he.not_ge (by simpa [hz] using hlarge)

end SpontaneousStochasticity.Deductions.Occupation
