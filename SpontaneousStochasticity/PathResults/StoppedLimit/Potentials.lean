module

public import SpontaneousStochasticity.PathResults.Interfaces.SelectionData
import SpontaneousStochasticity.Stopped.Terminal
import Mathlib.Topology.Algebra.Indicator

/-! # Zero extensions of the discounted occupations -/

public section

namespace SpontaneousStochasticity.PathResults.StoppedLimit

open Filter Homogenization MarkovProcess MeasureTheory ProbabilityTheory Set TopologicalSpace
open scoped BoundedContinuousFunction NNReal ENNReal Distributions Topology

noncomputable section

variable {d : ℕ}

local notation "Path" => ContinuousPath (Vec d)

open Viscous

variable {Q : Opens (Vec d)} {a : ℝ} {S : Set (Opens (Vec d))}
  {V : ℕ → Family d} {U : Potentials d}

theorem start_ae {μ : PathLaw d} {x : Vec d} (h : μ.toMeasure {w | w 0 = x} = 1) :
    ∀ᵐ w ∂μ.toMeasure, w 0 = x := by
  have hm : MeasurableSet {w : Path | w 0 = x} :=
    (ContinuousPath.continuous_eval 0).measurable (measurableSet_singleton x)
  exact (mem_ae_iff_prob_eq_one hm).mpr h

/-- Starting outside the open cube gives lifetime zero, also on the boundary. -/
theorem occupation_zero {L : Family d} (hL : markovFamily L) (a : ℝ) (f : 𝓓(Q, ℝ))
    (y : Vec d) (hy : y ∉ Q) : occupation L Q a f y = 0 := by
  apply integral_eq_zero_of_ae
  filter_upwards [start_ae (hL.2.1 y)] with w hw
  have he : ContinuousPath.exitTime (Q : Set (Vec d)) w = 0 := by
    refine le_zero_iff.mp ?_
    simpa only [ENNReal.coe_zero] using ContinuousPath.exitTime_le_of_notMem
      (Q : Set (Vec d)) w 0 (by rwa [hw])
  simp [occupationIntegral, he]

private theorem occupation_bound (L : Family d) (ha : 0 < a) {f : 𝓓(Q, ℝ)}
    {c : ℝ} (hf : ∀ y, ‖f y‖ ≤ c) (x : Vec d) : ‖occupation L Q a f x‖ ≤ c * a⁻¹ := by
  have hb : ∀ w : Path, ‖occupationIntegral (Q : Set (Vec d)) a (⇑f) w‖ ≤ c * a⁻¹ :=
    Stopped.norm_occupationIntegral_stopped_le ha ((norm_nonneg _).trans (hf 0)) hf
  simpa only [measureReal_def, measure_univ, ENNReal.toReal_one, mul_one, occupation] using
    norm_integral_le_of_norm_le_const (ae_of_all (L x).toMeasure hb)

private theorem continuous_occupation {L : Family d} (hL : markovFamily L)
    {f : 𝓓(Q, ℝ)} (hc : ContinuousOn (occupation L Q a f) (closure (Q : Set (Vec d)))) :
    Continuous (occupation L Q a f) := by
  have he : (Q : Set (Vec d)).indicator (occupation L Q a f) = occupation L Q a f := by
    ext y
    by_cases hy : y ∈ (Q : Set (Vec d))
    · exact indicator_of_mem hy _
    · rw [indicator_of_notMem hy, occupation_zero hL a f y hy]
  rw [← he]
  refine continuous_indicator (fun y hy => occupation_zero hL a f y ?_) hc
  rw [Q.isOpen.frontier_eq] at hy
  exact hy.2

/-- Lemma 7.5, Step 2. A single uniform bound and uniform convergence hold
on the full space after extension, with the given values on the closed cube. -/
theorem extensions (h : selectionData S V U) (hQ : Q ∈ S) (ha : 0 < a)
    (f : 𝓓(Q, ℝ)) {c : ℝ} (hf : ∀ y, ‖f y‖ ≤ c) :
    ∃ (u : C(Vec d, ℝ)) (v : ℕ → C(Vec d, ℝ)),
      EqOn (⇑u) (U Q a f) (closure (Q : Set (Vec d))) ∧ (∀ y ∉ Q, u y = 0) ∧
      (∀ y, ‖u y‖ ≤ c * a⁻¹) ∧ (∀ n, ⇑(v n) = occupation (V n) Q a f) ∧
      (∀ n y, ‖v n y‖ ≤ c * a⁻¹) ∧ TendstoUniformly (fun n => ⇑(v n)) (⇑u) atTop := by
  obtain ⟨hc, ht⟩ := h.2.2.2 Q hQ a ha f
  let v (n : ℕ) : C(Vec d, ℝ) :=
    ⟨occupation (V n) Q a f, continuous_occupation (h.2.1 n) (hc n)⟩
  let g := (Q : Set (Vec d)).indicator (U Q a f)
  have hz (y : Vec d) (hy : y ∉ Q) : g y = 0 := indicator_of_notMem hy _
  have he : EqOn g (U Q a f) (closure (Q : Set (Vec d))) := by
    intro y hy
    by_cases hmem : y ∈ (Q : Set (Vec d))
    · exact indicator_of_mem hmem _
    · rw [hz y hmem]
      exact tendsto_nhds_unique
        (tendsto_const_nhds.congr fun n => (occupation_zero (h.2.1 n) a f y hmem).symm)
        (ht.tendsto_at hy)
  have hlim : TendstoUniformly (fun n => ⇑(v n)) g atTop := by
    refine Metric.tendstoUniformly_iff.mpr fun ε hε => ?_
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp ht ε hε] with n hn y
    by_cases hy : y ∈ (Q : Set (Vec d))
    · rw [he (subset_closure hy)]
      exact hn y (subset_closure hy)
    · change dist (g y) (occupation (V n) Q a f y) < ε
      rw [hz y hy, occupation_zero (h.2.1 n) a f y hy, dist_self]
      exact hε
  have hb (n : ℕ) (y : Vec d) : ‖v n y‖ ≤ c * a⁻¹ := occupation_bound (V n) ha hf y
  have hg : Continuous g := hlim.continuous
    (Eventually.of_forall fun n => (v n).continuous).frequently
  exact ⟨⟨g, hg⟩, v, he, hz, fun y => le_of_tendsto (hlim.tendsto_at y).norm
    (Eventually.of_forall fun n => hb n y), fun _ => rfl, hb, hlim⟩

end

end SpontaneousStochasticity.PathResults.StoppedLimit
