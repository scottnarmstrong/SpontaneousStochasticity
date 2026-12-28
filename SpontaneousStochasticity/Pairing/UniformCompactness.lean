module

public import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Topology.MetricSpace.Equicontinuity

/-! # Uniform compactness of bounded Hölder families -/

public section

namespace SpontaneousStochasticity.Pairing

open Filter Set
open scoped Topology BoundedContinuousFunction

/-- Uniformly bounded maps having a shared positive Hölder exponent admit a
uniformly convergent subsequence. -/
theorem exists_pairing_uniform_subsequence
    {K E : Type*} [MetricSpace K] [CompactSpace K] [NormedAddCommGroup E] [ProperSpace E]
    (f : ℕ → C(K, E)) {α B H : ℝ} (hα : 0 < α)
    (hB : ∀ n x, ‖f n x‖ ≤ B)
    (hH : ∀ n x y, dist (f n x) (f n y) ≤ H * dist x y ^ α) :
    ∃ (g : C(K, E)) (σ : ℕ → ℕ), StrictMono σ ∧ Tendsto (f ∘ σ) atTop (𝓝 g) := by
  let e := ContinuousMap.equivBoundedOfCompact K E
  let S : Set (K →ᵇ E) := range (e ∘ f)
  have hec : Equicontinuous ((↑) : S → K → E) := by
    have hc : ContinuousAt (fun t : ℝ => H * t ^ α) 0 :=
      continuousAt_const.mul (continuousAt_id.rpow_const (Or.inr hα.le))
    have ht : Tendsto (fun t : ℝ => H * t ^ α) (𝓝 0) (𝓝 0) := by
      have ht' := hc.tendsto
      change Tendsto (fun t : ℝ => H * t ^ α) (𝓝 0) (𝓝 (H * (0 : ℝ) ^ α)) at ht'
      simpa only [Real.zero_rpow hα.ne', mul_zero] using ht' 
    apply Metric.equicontinuous_of_continuity_modulus _ ht
    rintro x y ⟨g, ⟨i, rfl⟩⟩
    exact hH i x y
  have hc : IsCompact (closure S) :=
    BoundedContinuousFunction.arzela_ascoli (Metric.closedBall (0 : E) B)
      (isCompact_closedBall _ _) S
      (by
        rintro g x ⟨i, rfl⟩
        rw [Metric.mem_closedBall, dist_zero_right]
        exact hB i x) hec
  obtain ⟨g, _, σ, hσ, ht⟩ := hc.isSeqCompact
    (x := e ∘ f) (fun i => subset_closure (mem_range_self i))
  refine ⟨e.symm g, σ, hσ, ?_⟩
  have he := ContinuousMap.isUniformEmbedding_equivBoundedOfCompact K E
  apply he.isInducing.tendsto_nhds_iff.mpr
  change Tendsto (e ∘ (f ∘ σ)) atTop (𝓝 (e (e.symm g)))
  rw [Equiv.apply_symm_apply]
  exact ht

end SpontaneousStochasticity.Pairing
