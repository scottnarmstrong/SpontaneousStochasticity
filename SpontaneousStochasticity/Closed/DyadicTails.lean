module

public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
public import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
public import Mathlib.Topology.Order.Real
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov

/-!
# Summable dyadic oscillations

The oscillations on adjacent dyadic viscosity intervals control the entire
positive-viscosity tail. Tonelli gives summable oscillations almost surely
when their expected values are summable.
-/

public section

namespace SpontaneousStochasticity.Closed

open Filter MeasureTheory Set
open scoped ENNReal Topology

private theorem closed_dyadicCover (J : ℕ) {x : ℝ} (hx : 0 < x)
    (hxJ : x < ((1 : ℝ) / 2) ^ J) :
    ∃ n ≥ J, x ∈ Icc (((1 : ℝ) / 2) ^ (n + 1)) (((1 : ℝ) / 2) ^ n) := by
  let q (n : ℕ) := ((1 : ℝ) / 2) ^ n
  have hq : Antitone q := pow_right_anti₀ (by norm_num) (by norm_num)
  have ht : Tendsto q atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hex : ∃ n : ℕ, q (n + 1) ≤ x := by
    obtain ⟨n, hn⟩ := (ht.eventually (gt_mem_nhds hx)).exists
    exact ⟨n, (hq n.le_succ).trans hn.le⟩
  let n := Nat.find hex
  have hn : q (n + 1) ≤ x := Nat.find_spec hex
  refine ⟨n, le_of_not_gt (fun h => hxJ.not_ge ((hq (by omega : n + 1 ≤ J)).trans hn)), hn, ?_⟩
  cases h : n with
  | zero => exact (hxJ.trans_le (hq (Nat.zero_le J))).le
  | succ m =>
    have hm : m < n := h.symm ▸ m.lt_succ_self
    have hmin := Nat.find_min hex hm
    exact le_of_lt (lt_of_not_ge hmin)

/-- Summable oscillations on closed dyadic intervals imply convergence in a
complete space along positive viscosities approaching zero. -/
theorem closed_tendsto_of_dyadic_oscillation {X : Type*} [EMetricSpace X] [CompleteSpace X]
    (U : Ioi (0 : ℝ) → X) (s : ℕ → ℝ≥0∞) (hs : ∑' n, s n ≠ ⊤)
    (hosc : ∀ n (mu nu : Ioi (0 : ℝ)),
      (mu : ℝ) ∈ Icc (((1 : ℝ) / 2) ^ (n + 1)) (((1 : ℝ) / 2) ^ n) →
      (nu : ℝ) ∈ Icc (((1 : ℝ) / 2) ^ (n + 1)) (((1 : ℝ) / 2) ^ n) →
        edist (U mu) (U nu) ≤ s n) :
    ∃ u, Tendsto U (comap Subtype.val (𝓝[>] (0 : ℝ))) (𝓝 u) := by
  let q (n : ℕ) : Ioi (0 : ℝ) := ⟨((1 : ℝ) / 2) ^ n, show 0 < ((1 : ℝ) / 2) ^ n by positivity⟩
  have hq (n : ℕ) : (q (n + 1) : ℝ) ≤ q n :=
    pow_right_anti₀ (by norm_num) (by norm_num) n.le_succ
  let l := comap (Subtype.val : Ioi (0 : ℝ) → ℝ) (𝓝[>] (0 : ℝ))
  have hl : l.NeBot := by
    apply comap_neBot
    intro t ht
    obtain ⟨x, hxt, hx⟩ := Filter.nonempty_of_mem
      (inter_mem ht (self_mem_nhdsWithin : Ioi (0 : ℝ) ∈ 𝓝[>] (0 : ℝ)))
    exact ⟨⟨x, hx⟩, hxt⟩
  apply cauchy_map_iff_exists_tendsto.mp
  refine EMetric.cauchy_iff.mpr ⟨(hl.map U).ne, fun ε hε => ?_⟩
  have hh : ∀ᶠ J in atTop, (∑' k, s (k + J)) < ε / 2 :=
    (ENNReal.tendsto_sum_nat_add s hs).eventually (gt_mem_nhds (ENNReal.half_pos hε.ne'))
  obtain ⟨J, hJ⟩ := hh.exists
  let S := {nu : Ioi (0 : ℝ) | (nu : ℝ) < q J}
  have hS : S ∈ l := preimage_mem_comap (mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (q J).property))
  have hdist (nu : Ioi (0 : ℝ)) (hnu : nu ∈ S) :
      edist (U (q J)) (U nu) ≤ ∑' k, s (k + J) := by
    obtain ⟨n, hn, hmem⟩ := closed_dyadicCover J nu.property hnu
    have hstep (i : ℕ) : edist (U (q i)) (U (q (i + 1))) ≤ s i :=
      hosc i _ _ ⟨hq i, le_rfl⟩ ⟨le_rfl, hq i⟩
    have hchain := edist_le_Ico_sum_of_edist_le hn (fun {i} _ _ => hstep i)
    have hfinal := hosc n (q n) nu ⟨hq n, le_rfl⟩ hmem
    apply (edist_triangle _ (U (q n)) _).trans
    apply (add_le_add hchain hfinal).trans
    rw [← Finset.sum_Ico_succ_top hn]
    calc
      _ = ∑ k ∈ Finset.Ico 0 (n + 1 - J), s (k + J) := by
        simp only [add_comm _ J, Finset.sum_Ico_add, add_zero,
          Nat.add_sub_of_le (hn.trans n.le_succ)]
      _ ≤ _ := ENNReal.sum_le_tsum _
  refine ⟨U '' S, image_mem_map hS, ?_⟩
  rintro _ ⟨mu, hmu, rfl⟩ _ ⟨nu, hnu, rfl⟩
  calc
    edist (U mu) (U nu) ≤ edist (U mu) (U (q J)) + edist (U (q J)) (U nu) :=
      edist_triangle _ _ _
    _ ≤ (∑' k, s (k + J)) + ∑' k, s (k + J) := by
      rw [edist_comm (U mu)]
      exact add_le_add (hdist mu hmu) (hdist nu hnu)
    _ < ε := (ENNReal.add_lt_add hJ hJ).trans_eq (ENNReal.add_halves ε)

/-- Summability of the expected oscillations gives a measurable full-measure
summability event. -/
theorem closed_dyadicSummabilityEvent {S : Type*} [MeasurableSpace S]
    (P : Measure S) [IsProbabilityMeasure P] (s : ℕ → S → ℝ≥0∞)
    (hm : ∀ n, Measurable (s n)) (hs : ∑' n, ∫⁻ j, s n j ∂P ≠ ⊤) :
    ∃ E : Set S, MeasurableSet E ∧ P E = 1 ∧ ∀ j ∈ E, ∑' n, s n j ≠ ⊤ := by
  have hmeas : Measurable (fun j => ∑' n, s n j) := Measurable.tsum hm
  have hfinite : ∫⁻ j, ∑' n, s n j ∂P ≠ ⊤ := by
    rwa [lintegral_tsum (fun n => (hm n).aemeasurable)]
  refine ⟨{j | (∑' n, s n j) < ⊤}, measurableSet_lt hmeas measurable_const, ?_, ?_⟩
  · rw [← measure_univ (μ := P)]
    exact (ae_iff_measure_eq (measurableSet_lt hmeas measurable_const).nullMeasurableSet).mp
      (ae_lt_top hmeas hfinite)
  · exact fun _ hj => hj.ne

end SpontaneousStochasticity.Closed
