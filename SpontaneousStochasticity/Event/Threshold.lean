module

public import SpontaneousStochasticity.Interfaces.Event
import SpontaneousStochasticity.SelectionGrid.Hull
import SpontaneousStochasticity.Model.OmegaReg.BorelCantelli
import Mathlib.Analysis.PSeries
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli

/-! # The common probability-one event for the centered exit thresholds -/

public section

namespace SpontaneousStochasticity.Event

open Filter MeasureTheory Set
open Interfaces.Event Interfaces.Gridselect
open scoped ENNReal Topology

/-- The measure of an event contained in the eventual occurrence of measurable
events is bounded by the lower limit of their measures. -/
theorem event_measure_le_liminf_of_eventually_mem {α ι : Type*} [MeasurableSpace α]
    {μ : Measure α} {F : Filter ι} [F.IsCountablyGenerated] [F.NeBot]
    {A : Set α} {B : ι → Set α} (hA : MeasurableSet A) (hB : ∀ i, MeasurableSet (B i))
    (h : ∀ x ∈ A, ∀ᶠ i in F, x ∈ B i) :
    μ A ≤ liminf (fun i => μ (B i)) F := by
  classical
  rw [← lintegral_indicator_one hA]
  calc
    _ ≤ ∫⁻ x, liminf (fun i => (B i).indicator (1 : α → ℝ≥0∞) x) F ∂μ := by
      apply lintegral_mono
      intro x
      by_cases hx : x ∈ A
      · rw [indicator_of_mem hx, Pi.one_apply]
        exact le_liminf_of_le (h := (h x hx).mono fun i hi => by rw [indicator_of_mem hi, Pi.one_apply])
      · rw [indicator_of_notMem hx]
        exact bot_le
    _ ≤ liminf (fun i => μ (B i)) F := by
      simpa only [lintegral_indicator_one (hB _)] using
        (lintegral_liminf_le (μ := μ) (u := F) (f := fun i => (B i).indicator 1)
          (fun i => measurable_const.indicator (hB i) :
            ∀ i, Measurable ((B i).indicator (1 : α → ℝ≥0∞))))

private theorem event_measurable_threshold_liminf {d : ℕ}
    (S : ℤ → ℕ+ → ShellSequence d → ℝ≥0∞) (hS : ∀ m l, Measurable (S m l)) (m : ℤ) :
    Measurable (limitThresholdLiminf S m) :=
  Measurable.liminf' (hS m) atTop_countable_basis (fun _ => Set.to_countable _)

/-- The viscosity-uniform exponential tail passes to the dyadic lower limit. -/
theorem event_threshold_liminf_tail {d : ℕ} (P : ProbabilityMeasure (ShellSequence d))
    (S : ℤ → ℕ+ → ShellSequence d → ℝ≥0∞) (c C : ℝ)
    (hS : ∀ m l, Measurable (S m l))
    (htail : ∀ (m : ℤ) (l : ℕ+) (u : ℝ), 0 ≤ u →
      P.toMeasure {j | ENNReal.ofReal u < S m l j} ≤ ENNReal.ofReal (C * Real.exp (-c * u)))
    (m : ℤ) (u : ℝ) (hu : 0 ≤ u) :
    let tails := fun l => P.toMeasure {j | ENNReal.ofReal u < S m l j}
    P.toMeasure {j | ENNReal.ofReal u < limitThresholdLiminf S m j} ≤ liminf tails atTop ∧
      liminf tails atTop ≤ ENNReal.ofReal (C * Real.exp (-c * u)) := by
  intro tails
  refine ⟨event_measure_le_liminf_of_eventually_mem
    (F := atTop) (B := fun l => {j | ENNReal.ofReal u < S m l j})
    (measurableSet_lt measurable_const (event_measurable_threshold_liminf S hS m))
    (fun l => measurableSet_lt measurable_const (hS m l)) (fun j hj => ?_), ?_⟩
  · change ENNReal.ofReal u < liminf (fun l : ℕ+ => S m l j) atTop at hj
    exact eventually_lt_of_lt_liminf hj
  · exact liminf_le_of_frequently_le' (Eventually.of_forall fun l => htail m l u hu).frequently

private theorem event_measurable_threshold_log_bound {d : ℕ} (a : ℝ)
    (S : ℤ → ℕ+ → ShellSequence d → ℝ≥0∞) (hS : ∀ m l, Measurable (S m l)) :
    MeasurableSet {j | limitThresholdLogBound a S j} := by
  classical
  have heq : {j | limitThresholdLogBound a S j} =
      ⋃ n : ℕ+, ⋂ m : ℤ, ⋂ _ : n.val ≤ m.natAbs,
        {j | limitThresholdLiminf S m j ≤ ENNReal.ofReal (a * Real.log (2 + m.natAbs))} := by
    ext j
    simp only [mem_ofPred_eq, limitThresholdLogBound, mem_iUnion, mem_iInter]
  rw [heq]
  exact MeasurableSet.iUnion fun _ => MeasurableSet.iInter fun m =>
    MeasurableSet.iInter fun _ =>
      measurableSet_le (event_measurable_threshold_liminf S hS m) measurable_const

private theorem event_summable_log_tail (C : ℝ) :
    Summable (fun m : ℤ => C * (1 / (2 + (m.natAbs : ℝ)) ^ (3 : ℕ))) := by
  have hn : Summable (fun n : ℕ => 1 / (2 + (n : ℝ)) ^ (3 : ℕ)) := by
    simpa only [Nat.cast_add, Nat.cast_ofNat, add_comm] using
      (summable_nat_add_iff (f := fun n : ℕ => 1 / (n : ℝ) ^ (3 : ℕ)) 2).mpr
        (Real.summable_one_div_nat_pow.mpr (by decide))
  exact (summable_int_iff_summable_nat_and_neg.mpr
    ⟨by simpa only [Int.natAbs_natCast] using hn,
     by simpa only [Int.natAbs_neg, Int.natAbs_natCast] using hn⟩).mul_left C

/-- Borel–Cantelli gives the eventual logarithmic bound at coefficient `3 / c`. -/
theorem event_threshold_log_bound {d : ℕ} (P : ProbabilityMeasure (ShellSequence d))
    (S : ℤ → ℕ+ → ShellSequence d → ℝ≥0∞) (c C : ℝ) (hc : 0 < c)
    (hS : ∀ m l, Measurable (S m l))
    (htail : ∀ (m : ℤ) (l : ℕ+) (u : ℝ), 0 ≤ u →
      P.toMeasure {j | ENNReal.ofReal u < S m l j} ≤ ENNReal.ofReal (C * Real.exp (-c * u))) :
    MeasurableSet {j | limitThresholdLogBound (3 / c) S j} ∧
      P.toMeasure {j | limitThresholdLogBound (3 / c) S j} = 1 := by
  let a := 3 / c
  let bad (m : ℤ) := {j | ENNReal.ofReal (a * Real.log (2 + m.natAbs)) < limitThresholdLiminf S m j}
  have hbad (m : ℤ) : P.toMeasure (bad m) ≤
      ENNReal.ofReal (C * (1 / (2 + (m.natAbs : ℝ)) ^ (3 : ℕ))) := by
    have hlog : 0 ≤ Real.log (2 + (m.natAbs : ℝ)) := Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) m.natAbs])
    obtain ⟨h₁, h₂⟩ := event_threshold_liminf_tail P S c C hS htail m
      (a * Real.log (2 + m.natAbs)) (mul_nonneg (by positivity) hlog)
    have h := h₁.trans h₂
    have harg : -c * (a * Real.log (2 + (m.natAbs : ℝ))) =
        -(3 * Real.log (2 + (m.natAbs : ℝ))) := by
      dsimp only [a]
      field_simp
    rw [harg, Real.exp_neg] at h
    have hexp : Real.exp (3 * Real.log (2 + (m.natAbs : ℝ))) =
        (2 + (m.natAbs : ℝ)) ^ (3 : ℕ) := by
      rw [← Nat.cast_ofNat (R := ℝ) (n := 3), Real.exp_nat_mul, Real.exp_log (by positivity)]
    rw [hexp] at h
    simpa only [one_div] using h
  have hfin : (∑' m, P.toMeasure (bad m)) ≠ ⊤ :=
    ne_top_of_le_ne_top (event_summable_log_tail C).tsum_ofReal_ne_top (ENNReal.tsum_le_tsum hbad)
  have hm := event_measurable_threshold_log_bound a S hS
  refine ⟨hm, (mem_ae_iff_prob_eq_one hm).mp ?_⟩
  filter_upwards [ae_finite_setOfPred_mem hfin] with j hj
  obtain ⟨N, hN⟩ := (hj.image Int.natAbs).bddAbove
  refine ⟨⟨N + 1, Nat.succ_pos N⟩, fun m hm => le_of_not_gt fun h => ?_⟩
  have hle : m.natAbs ≤ N := hN ⟨m, h, rfl⟩
  exact Nat.not_succ_le_self N (hm.trans hle)

/-- The countable hull of the occupation, logarithmic-threshold and dyadic exit events. -/
theorem event_limit_hull
    {d : ℕ} {gamma cstar a : ℝ} (P : ProbabilityMeasure (ShellSequence d))
    (hP : ShellLaw d gamma cstar P) (occ : Set (ShellSequence d))
    (hocc : MeasurableSet occ) (hocc₁ : P.toMeasure occ = 1)
    (S : ℤ → ℕ+ → ShellSequence d → ℝ≥0∞) (D : ℤ → ℕ+ → Set (ShellSequence d))
    (hlog : MeasurableSet {j | limitThresholdLogBound a S j})
    (hlog₁ : P.toMeasure {j | limitThresholdLogBound a S j} = 1)
    (hD : ∀ m l, MeasurableSet (D m l) ∧ P.toMeasure (D m l) = 1) :
    let star := omegaStar gamma a occ S D
    MeasurableSet star ∧ P.toMeasure star = 1 ∧ SignInvariant star ∧
    (∀ m : ℤ, Shell.dilate gamma m ⁻¹' star = star) ∧
    star ⊆ occ ∩ (⋂ m : ℤ, ⋂ l : ℕ+, D m l) ∧ ∀ j ∈ star, limitThresholdLogBound a S j := by
  let A := occ ∩ {j | limitThresholdLogBound a S j} ∩ ⋂ m : ℤ, ⋂ l : ℕ+, D m l
  have hA : MeasurableSet A := (hocc.inter hlog).inter
    (MeasurableSet.iInter fun m => MeasurableSet.iInter fun l => (hD m l).1)
  have hA₁ : P.toMeasure A = 1 := by
    apply (mem_ae_iff_prob_eq_one hA).mp
    have hall : ∀ᵐ j ∂P.toMeasure, ∀ m l, j ∈ D m l :=
      ae_all_iff.mpr fun m => ae_all_iff.mpr fun l =>
        (mem_ae_iff_prob_eq_one (hD m l).1).mpr (hD m l).2
    filter_upwards [(mem_ae_iff_prob_eq_one hocc).mpr hocc₁,
      (mem_ae_iff_prob_eq_one hlog).mpr hlog₁, hall] with j hjocc hjlog hjD
    exact ⟨⟨hjocc, hjlog⟩, mem_iInter.mpr fun m => mem_iInter.mpr (hjD m)⟩
  obtain ⟨hm, hfull, hsub, hsign, hdilate⟩ :=
    SelectionGrid.selectionSymmetryHullStmt_cond gamma cstar P hP A hA hA₁
  exact ⟨hm, hfull, hsign, hdilate, fun _ hj => ⟨(hsub hj).1.1, (hsub hj).2⟩,
    fun _ hj => (hsub hj).1.2⟩

/-- The final event carries selection and the dyadic exit bounds. -/
theorem limitEventStmt_cond : limitEventStmt := by
  intro d hd cstar _ c C hc _hC
  refine ⟨3 / c, by positivity, ?_⟩
  intro gamma hg P hP occ hocc hocc₁ delta Creg C₀ ep S hS htail D hD
  obtain ⟨hlog, hlog₁⟩ := event_threshold_log_bound P S c C hc hS htail
  exact event_limit_hull P hP occ hocc hocc₁ S D hlog hlog₁
    (fun m l => ⟨(hD m l).1, (hD m l).2.1⟩)

/-- The common logarithmic-threshold event inside the regular sample space. -/
theorem selectionEventStmt_cond : selectionEventStmt := by
  intro d _hd cstar _ c C hc _hC
  refine ⟨3 / c, by positivity, ?_⟩
  intro gamma hg P hP delta Creg C₀ ep S hS htail
  obtain ⟨hlog, hlog₁⟩ := event_threshold_log_bound P S c C hc hS htail
  let A := OmegaReg d gamma ∩ {j | limitThresholdLogBound (3 / c) S j}
  have hreg := Model.omegaReg_measurableSet (d := d) gamma
  have hA : MeasurableSet A := hreg.inter hlog
  have hA₁ : P.toMeasure A = 1 := by
    apply (mem_ae_iff_prob_eq_one hA).mp
    have hr : ∀ᵐ j ∂P.toMeasure, j ∈ OmegaReg d gamma :=
      (mem_ae_iff_prob_eq_one hreg).mpr (Model.omegaReg_measure_eq_one P hP)
    filter_upwards [hr, (mem_ae_iff_prob_eq_one hlog).mpr hlog₁] with j hj hjlog
    exact ⟨hj, hjlog⟩
  obtain ⟨hm, hfull, hsub, hsign, hdilate⟩ :=
    SelectionGrid.selectionSymmetryHullStmt_cond gamma cstar P hP A hA hA₁
  exact ⟨selectionSymmetryHull gamma A, hm, hfull, hsign, hdilate,
    fun _ hj => (hsub hj).1, fun _ hj => (hsub hj).2⟩

end SpontaneousStochasticity.Event
