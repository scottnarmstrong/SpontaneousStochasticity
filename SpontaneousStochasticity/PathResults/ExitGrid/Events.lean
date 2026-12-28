module

public import SpontaneousStochasticity.PathResults.Interfaces.Events
import SpontaneousStochasticity.Assembly.SelectionGrid
import SpontaneousStochasticity.SelectionGrid.Scales
import SpontaneousStochasticity.Tight.Event

/-! # The common full event of Lemma 7.13 -/

public section

namespace SpontaneousStochasticity.PathResults.ExitGrid

open Algsuperdiff.StochasticProcess.Common.Regularity.Campanato (triadicLattice)
open Filter Homogenization MarkovProcess MeasureTheory Set Viscous
open Interfaces.Gridselect Interfaces.Tight
open scoped ENNReal NNReal Topology

variable {d : ℕ} {γ c : ℝ} {hd : 2 ≤ d} {hg : 0 < γ ∧ γ ≤ 1 / 32}
  {P : ProbabilityMeasure (ShellSequence d)} {A : ExitEvents d} {k : ℕ → ℕ}

/-- Restriction to a full event and reduction of the exponential rate preserve
both single-cube estimates, including the estimate for the limiting resolvent. -/
theorem restrict_exit_event {B E : Set (ShellSequence d)} {m n : ℤ} {z : Vec d} {a : ℝ}
    (hB : MeasurableSet B) (hfull : P.toMeasure B = 1) (hca : c ≤ a)
    (h : isSmallViscosityExitEvent hd hg P a m n z E) :
    isSmallViscosityExitEvent hd hg P c m n z (E ∩ B) := by
  obtain ⟨hm, hp, hr, h⟩ := h
  have hmul := mul_le_mul_of_nonneg_right hca (show 0 ≤ (3 : ℝ) ^ (m - n) by positivity)
  refine ⟨hm.inter hB, ?_, (inter_subset_left.trans hr), ?_⟩
  · rw [Set.inter_comm, Measure.measure_inter_eq_of_ae ((mem_ae_iff_prob_eq_one hB).mpr hfull)]
    apply le_trans _ hp
    apply tsub_le_tsub_left
    exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (by linarith only [hmul]))
  intro j
  obtain ⟨⟨b, hb, hcap, he⟩, hl⟩ := h ⟨j.1, j.2.1⟩
  refine ⟨⟨b, hb, hcap, ?_⟩, ?_⟩
  · intro neg x hx ν hν t ht
    exact (he neg x hx ν hν t ht).trans (ENNReal.ofReal_le_ofReal
      (Real.exp_le_exp.mpr (sub_le_sub_left hmul _)))
  · intro neg
    obtain ⟨f, v, hf, hv, hl'⟩ := hl neg
    refine ⟨f, v, hf, hv, fun x hx => (hl' x hx).trans (Real.exp_le_exp.mpr ?_)⟩
    linarith only [hmul]

/-- The gap at a positive level also serves at the corresponding negative level. -/
theorem gap_at_abs (hk : ∀ N : ℕ, 1 ≤ N → isLimitGridGap d c N (k N))
    {m : ℤ} (hm : m ≠ 0) : isLimitGridGap d c m (k m.natAbs) := by
  simpa only [isLimitGridGap, Int.natAbs_natCast] using hk m.natAbs (by omega)

/-- Choose the least gap independently of the shell law. -/
theorem exists_gaps (d : ℕ) (hc : 0 < c) :
    ∃ k : ℕ → ℕ, ∀ N : ℕ, 1 ≤ N → isLimitGridGap d c N (k N) := by
  have h (N : ℕ) (hN : 1 ≤ N) :=
    (SelectionGrid.limitGridGapExistsUnique d c hc N (by omega)).exists
  choose! k hk using h
  exact ⟨k, hk⟩

private theorem grid_measurable {B : Set (ShellSequence d)} (hB : MeasurableSet B)
    (hk : ∀ N : ℕ, 1 ≤ N → isLimitGridGap d c N (k N))
    (hA : ∀ m n : ℤ, (d : ℤ) + 3 ≤ m - n →
      ∀ z ∈ triadicLattice (d := d) ((3 : ℝ) ^ (m - 2)), MeasurableSet (A m n z)) :
    MeasurableSet (gridEvent B A k) := by
  let S (N : ℕ) := ⋂ m ∈ ({(N : ℤ), -(N : ℤ)} : Set ℤ),
    ⋂ z ∈ limitExitGrid d m 3, A m (m - k N) z
  have hS (N : ℕ) (hN : 1 ≤ N) : MeasurableSet (S N) := by
    refine (Set.toFinite _).measurableSet_biInter fun m _ => ?_
    have hf : (limitExitGrid d m 3).Finite :=
      Tight.tight_lattice_inter_cube_finite (by positivity) _
    refine hf.measurableSet_biInter fun z hz => hA _ _ ?_ z hz.1
    have := (hk N hN).1.1
    omega
  have he : gridEvent B A k = B ∩ ⋃ M : ℕ, ⋂ N ≥ M + 1, S N := by
    ext j
    simp only [gridEvent, mem_inter_iff, mem_ofPred_eq, eventually_atTop,
      mem_iUnion, mem_iInter, S]
    exact and_congr_right fun _ => ⟨fun ⟨M, h⟩ => ⟨M, fun N hN => h N (by omega)⟩,
      fun ⟨M, h⟩ => ⟨M + 1, h⟩⟩
  rw [he]
  exact hB.inter (MeasurableSet.iUnion fun M => MeasurableSet.iInter fun N =>
    MeasurableSet.iInter fun hN => hS N (by omega))

/-- The simultaneous grid law implies full measure for the radius-three
event. The same choice of gaps has a linear bound on its triadic factors. -/
theorem grid_probability {B : Set (ShellSequence d)} (hB : MeasurableSet B)
    (hfull : P.toMeasure B = 1) (hc : c ∈ Ioc (0 : ℝ) 1)
    (hk : ∀ N : ℕ, 1 ≤ N → isLimitGridGap d c N (k N))
    (hA : ∀ m n : ℤ, (d : ℤ) + 3 ≤ m - n →
      ∀ z ∈ triadicLattice (d := d) ((3 : ℝ) ^ (m - 2)),
        isSmallViscosityExitEvent hd hg P c m n z (A m n z)) :
    MeasurableSet (gridEvent B A k) ∧ P.toMeasure (gridEvent B A k) = 1 ∧
      ∃ C : ℝ, ∀ᶠ N in atTop, (3 : ℝ) ^ (k N) ≤ C * N := by
  have hm := grid_measurable hB hk (A := A) fun m n h z hz => (hA m n h z hz).1
  obtain ⟨C, _, hC⟩ := SelectionGrid.limitKmStmt_holds d hd c hc.1 hc.2
  specialize hC P A (fun m n h z hz => ⟨(hA m n h z hz).1, (hA m n h z hz).2.1⟩)
  refine ⟨hm, ?_, C, ?_⟩
  · let K (m : {m : ℤ // m ≠ 0}) := k m.1.natAbs
    have hx : MeasurableSet (omegaEx K A) ∧ P.toMeasure (omegaEx K A) = 1 := by
      apply SelectionGrid.selectionGridEventStmt_holds hd P K A
      intro m R z hz
      have hgap := gap_at_abs hk m.2
      have hdk := hgap.1.1
      refine ⟨(hA m.1 _ ?_ z hz.1).1, ((hC m.1 m.2 _ hgap).2.2 z hz.1).2⟩
      unfold limitGridInnerScale K
      omega
    apply (mem_ae_iff_prob_eq_one hm).mp
    filter_upwards [(mem_ae_iff_prob_eq_one hB).mpr hfull,
      (mem_ae_iff_prob_eq_one hx.1).mpr hx.2] with j hj hj'
    obtain ⟨M, hM⟩ := hj' 3
    refine ⟨hj, ?_⟩
    filter_upwards [eventually_ge_atTop M.val] with N hN m hmem
    have ha : m.natAbs = N := by
      rcases hmem with rfl | h
      · simp
      · rw [Set.mem_singleton_iff.mp h]
        simp
    have hpos : 0 < M.val := M.2
    have h := hM ⟨m, by omega⟩ (by change m.natAbs ≥ M.val; omega)
    simpa only [limitGridInnerScale, K, ha] using h
  · filter_upwards [eventually_ge_atTop 1] with N hN
    simpa only [Int.natAbs_natCast] using (hC N (by omega) _ (hk N hN)).2.1

end SpontaneousStochasticity.PathResults.ExitGrid
