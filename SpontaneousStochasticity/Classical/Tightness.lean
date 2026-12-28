module

public import Homogenization.Ambient.Euclidean
public import MarkovProcess.Path.Basic
public import Mathlib.MeasureTheory.Measure.Tight
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.MetricSpace.Equicontinuity
import Mathlib.Topology.Instances.NNReal.Lemmas
import Mathlib.Topology.UniformSpace.Ascoli

/-! # The compactness criterion for continuous path laws -/

public section

open Filter Set MeasureTheory Homogenization MarkovProcess TopologicalSpace
open scoped ENNReal NNReal Topology

namespace SpontaneousStochasticity.Classical

/-- The supremum of increments of duration at most `δ` on `[0,T]`. -/
@[expose] noncomputable def pathModulus {d : ℕ} (X : ContinuousPath (Vec d))
    (T δ : ℝ≥0) : ℝ :=
  sSup {r | ∃ s t : ℝ≥0, s ≤ t ∧ t ≤ T ∧ t - s ≤ δ ∧ r = euclideanDist (X t) (X s)}

private theorem pathModulus_bdd {d : ℕ} (X : ContinuousPath (Vec d)) (T δ : ℝ≥0) :
    BddAbove {r | ∃ s t : ℝ≥0, s ≤ t ∧ t ≤ T ∧ t - s ≤ δ ∧ r = euclideanDist (X t) (X s)} := by
  have hc : Continuous (fun t ↦ HilbertVec.ofVec (X t)) :=
    (HilbertVec.continuousLinearEquivVec d).symm.continuous.comp X.continuous
  obtain ⟨R, hR⟩ := ((isCompact_Icc (a := (0 : ℝ≥0)) (b := T)).image hc).isBounded.exists_norm_le
  refine ⟨R + R, ?_⟩
  rintro r ⟨s, t, hst, ht, _, rfl⟩
  rw [euclideanDist_eq_norm_sub_ofVec, ← dist_eq_norm]
  exact (dist_le_norm_add_norm _ _).trans (add_le_add
    (hR _ ⟨t, ⟨zero_le, ht⟩, rfl⟩) (hR _ ⟨s, ⟨zero_le, hst.trans ht⟩, rfl⟩))

private theorem path_supDist_le_euclidean {d : ℕ} (x y : Vec d) :
    dist x y ≤ euclideanDist x y := by
  rw [dist_eq_norm]
  change ‖x - y‖ ≤ euclideanNorm (x - y)
  rw [euclideanNorm_eq_norm_ofVec]
  exact HilbertVec.norm_le_norm_ofVec (x - y)

private theorem pathModulus_le_iff {d : ℕ} (X : ContinuousPath (Vec d))
    (T δ : ℝ≥0) (a : ℝ) :
    pathModulus X T δ ≤ a ↔
      ∀ s t : ℝ≥0, s ≤ t → t ≤ T → t - s ≤ δ → euclideanDist (X t) (X s) ≤ a := by
  constructor
  · intro h s t hst ht hd
    exact (le_csSup (pathModulus_bdd X T δ) ⟨s, t, hst, ht, hd, rfl⟩).trans h
  · intro h
    apply csSup_le
    · exact ⟨0, 0, 0, le_rfl, zero_le, by simp, by simp⟩
    · rintro r ⟨s, t, hst, ht, hd, rfl⟩
      exact h s t hst ht hd

private theorem isClosed_pathModulus_le {d : ℕ} (T δ : ℝ≥0) (a : ℝ) :
    IsClosed {X : ContinuousPath (Vec d) | pathModulus X T δ ≤ a} := by
  have heq : {X : ContinuousPath (Vec d) | pathModulus X T δ ≤ a} =
      ⋂ (s : ℝ≥0) (t : ℝ≥0) (_h : s ≤ t) (_hT : t ≤ T) (_hδ : t - s ≤ δ),
          {X | euclideanDist (X t) (X s) ≤ a} := by
    ext X
    simpa only [mem_ofPred_eq, mem_iInter] using pathModulus_le_iff X T δ a
  rw [heq]
  simp only [euclideanDist_eq_norm_sub_ofVec]
  have hc (t : ℝ≥0) : Continuous (fun (X : ContinuousPath (Vec d)) ↦ HilbertVec.ofVec (X t)) :=
    (HilbertVec.continuousLinearEquivVec d).symm.continuous.comp (continuous_eval_const t)
  exact isClosed_iInter fun s ↦ isClosed_iInter fun t ↦ isClosed_iInter fun _ ↦
    isClosed_iInter fun _ ↦ isClosed_iInter fun _ ↦
      isClosed_le ((hc t).sub (hc s)).norm continuous_const

private theorem bounded_evaluations {d : ℕ} {S : Set (ContinuousPath (Vec d))}
    (he : Equicontinuous (fun (X : S) (t : ℝ≥0) ↦ X.val t))
    (hzero : ∃ R : ℝ, ∀ X : S, ‖X.val 0‖ ≤ R) (t : ℝ≥0) :
    ∃ R : ℝ, ∀ X : S, ‖X.val t‖ ≤ R := by
  let B : Set ℝ≥0 := {t | ∃ R : ℝ, ∀ X : S, ‖X.val t‖ ≤ R}
  have localTransfer (s : ℝ≥0) : ∃ δ > 0, ∀ t, dist t s < δ → (s ∈ B ↔ t ∈ B) := by
    obtain ⟨δ, hδ, h⟩ := Metric.equicontinuousAt_iff.mp (he s) 1 zero_lt_one
    refine ⟨δ, hδ, fun t ht ↦ ?_⟩
    have hst (X : S) : dist (X.val s) (X.val t) ≤ 1 := (h t ht X).le
    constructor
    · rintro ⟨R, hR⟩
      refine ⟨1 + R, fun X ↦ ?_⟩
      rw [← dist_zero_right]
      exact (dist_triangle _ (X.val s) _).trans (add_le_add
        (by simpa only [dist_comm] using hst X) (by simpa only [dist_zero_right] using hR X))
    · rintro ⟨R, hR⟩
      refine ⟨1 + R, fun X ↦ ?_⟩
      rw [← dist_zero_right]
      exact (dist_triangle _ (X.val t) _).trans (add_le_add
        (hst X) (by simpa only [dist_zero_right] using hR X))
  have hB : IsClopen B := by
    constructor
    · rw [← isOpen_compl_iff]
      refine isOpen_iff_mem_nhds.mpr fun s hs ↦ ?_
      obtain ⟨δ, hδ, h⟩ := localTransfer s
      exact mem_of_superset (Metric.ball_mem_nhds s hδ) fun t ht ↦
        fun htb ↦ hs ((h t ht).mpr htb)
    · refine isOpen_iff_mem_nhds.mpr fun s hs ↦ ?_
      obtain ⟨δ, hδ, h⟩ := localTransfer s
      exact mem_of_superset (Metric.ball_mem_nhds s hδ) fun t ht ↦ (h t ht).mp hs
  have hu := hB.eq_univ ⟨0, hzero⟩
  have ht : t ∈ B := hu ▸ mem_univ t
  exact ht

/-- Compact starts and uniformly small probabilities of large increments give tightness. -/
theorem tightness_criterion {d : ℕ} (K : Set (Vec d)) (hK : IsCompact K)
    (P : Set (Measure (ContinuousPath (Vec d))))
    (hprob : ∀ μ ∈ P, IsProbabilityMeasure μ)
    (hstart : ∀ μ ∈ P, μ {X | X 0 ∈ K} = 1)
    (hmod : ∀ (T : ℝ≥0), 0 < T → ∀ η : ℝ, 0 < η →
      Tendsto (fun δ : ℝ≥0 ↦ ⨆ μ ∈ P, μ {X | η < pathModulus X T δ})
        (𝓝[>] 0) (𝓝 0)) :
    IsTightMeasureSet P := by
  classical
  rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le]
  intro ε hε
  let T (n : ℕ) : ℝ≥0 := (n : ℝ≥0) + 1
  let a (n : ℕ) : ℝ := ((n : ℝ) + 1)⁻¹
  let b (n : ℕ) : ℝ≥0∞ := ε * 2 ^ (-1 - (n : ℤ))
  have hb (n : ℕ) : 0 < b n := by
    dsimp [b]
    rw [show (-1 - (n : ℤ)) = -((n + 1 : ℕ) : ℤ) by push_cast; ring,
      ENNReal.zpow_neg, zpow_natCast]
    exact pos_iff_ne_zero.mpr (mul_ne_zero hε.ne'
      (ENNReal.inv_ne_zero.mpr (ENNReal.pow_ne_top (by norm_num))))
  have chooseScale (n : ℕ) : ∃ δ : ℝ≥0, 0 < δ ∧
      ∀ μ ∈ P, μ {X | a n < pathModulus X (T n) δ} ≤ b n := by
    have hl := hmod (T n) (by dsimp [T]; positivity) (a n) (by dsimp [a]; positivity)
    obtain ⟨δ, hδ, hd⟩ :=
      (eventually_mem_nhdsWithin.and ((tendsto_order.mp hl).2 _ (hb n))).exists
    exact ⟨δ, hδ, fun μ hμ ↦ (le_iSup₂ μ hμ).trans hd.le⟩
  choose δ hδ hbound using chooseScale
  let start : Set (ContinuousPath (Vec d)) := {X | X 0 ∈ K}
  let good (n : ℕ) : Set (ContinuousPath (Vec d)) := {X | pathModulus X (T n) (δ n) ≤ a n}
  let S := start ∩ ⋂ n, good n
  have hstartClosed : IsClosed start := hK.isClosed.preimage (continuous_eval_const 0)
  have hS : IsClosed S := hstartClosed.inter (isClosed_iInter fun n ↦ isClosed_pathModulus_le ..)
  have he : Equicontinuous (fun (X : S) (t : ℝ≥0) ↦ X.val t) := by
    intro s
    rw [Metric.equicontinuousAt_iff]
    intro η hη
    obtain ⟨n, hn⟩ := exists_nat_gt (max (s : ℝ) η⁻¹)
    have hs : s < T n := by
      change (s : ℝ) < (T n : ℝ)
      simp only [T, NNReal.coe_add, NNReal.coe_natCast, NNReal.coe_one]
      linarith [le_max_left (s : ℝ) η⁻¹]
    have ha : a n < η := by
      dsimp [a]
      exact (inv_lt_comm₀ (by positivity) hη).2 (by linarith [le_max_right (s : ℝ) η⁻¹])
    refine ⟨min (δ n : ℝ) ((T n : ℝ) - s), lt_min (hδ n) (sub_pos.mpr hs),
      fun t ht X ↦ ?_⟩
    have htδ := (lt_min_iff.mp ht).1
    have htT := (lt_min_iff.mp ht).2
    have htT' : t ≤ T n := by
      change |(t : ℝ) - s| < _ at htT
      exact_mod_cast (show (t : ℝ) ≤ T n by linarith [(abs_lt.mp htT).2])
    have hg := pathModulus_le_iff X.val (T n) (δ n) (a n) |>.mp
      (mem_iInter.mp X.property.2 n)
    apply (path_supDist_le_euclidean _ _).trans_lt
    rcases le_total s t with hst | hts
    · rw [euclideanDist_comm]
      apply lt_of_le_of_lt (hg s t hst htT' ?_) ha
      change |(t : ℝ) - s| < _ at htδ
      exact_mod_cast (show (t : ℝ) - s ≤ δ n from (abs_lt.mp htδ).2.le)
    · apply lt_of_le_of_lt (hg t s hts hs.le ?_) ha
      change |(t : ℝ) - s| < _ at htδ
      exact_mod_cast (show (s : ℝ) - t ≤ δ n by linarith [(abs_lt.mp htδ).1])
  obtain ⟨R, hR⟩ := hK.isBounded.exists_norm_le
  have hpoint := bounded_evaluations he ⟨R, fun X ↦ hR _ X.property.1⟩
  refine ⟨S, ?_, ?_⟩
  · rw [← hS.closure_eq]
    let family := {A : Set ℝ≥0 | IsCompact A}
    have hemb := ContinuousMap.isUniformEmbedding_toUniformOnFunIsCompact
      (α := ℝ≥0) (β := Vec d)
    apply ArzelaAscoli.isCompact_closure_of_isClosedEmbedding (𝔖 := family)
        (F := fun X : ContinuousPath (Vec d) ↦ (X : ℝ≥0 → Vec d)) (fun _ h ↦ h)
    · exact ⟨hemb.isEmbedding, by
        change IsClosed (range (ContinuousMap.toUniformOnFunIsCompact (α := ℝ≥0) (β := Vec d)))
        rw [ContinuousMap.range_toUniformOnFunIsCompact]
        exact UniformOnFun.isClosed_setOfPred_continuous CompactlyCoherentSpace.isCoherentWith⟩
    · exact fun _ _ ↦ he.equicontinuousOn _
    · intro A _ t _
      obtain ⟨L, hL⟩ := hpoint t
      exact ⟨Metric.closedBall 0 L, isCompact_closedBall _ _, fun X hX ↦ by
        simpa only [Metric.mem_closedBall, dist_zero_right] using hL ⟨X, hX⟩⟩
  · intro μ hμ
    let := hprob μ hμ
    have hnull : μ startᶜ = 0 := by
      have h := prob_add_prob_compl (μ := μ) hstartClosed.measurableSet
      rw [hstart μ hμ] at h
      exact (ENNReal.add_right_inj (by norm_num : (1 : ℝ≥0∞) ≠ ∞)).mp (h.trans (add_zero _).symm)
    have hcomp : Sᶜ = startᶜ ∪ ⋃ n, (good n)ᶜ := by
      ext X
      simp only [S, compl_inter, compl_iInter]
    rw [hcomp]
    calc
      μ (startᶜ ∪ ⋃ n, (good n)ᶜ) ≤ μ startᶜ + μ (⋃ n, (good n)ᶜ) := measure_union_le _ _
      _ ≤ ∑' n, b n := by
        rw [hnull, zero_add]
        refine (measure_iUnion_le _).trans (ENNReal.tsum_le_tsum fun n ↦ ?_)
        simpa only [good, compl_ofPred, not_le] using hbound n μ hμ
      _ = ε := by
        simp only [b, ENNReal.tsum_mul_left, ENNReal.tsum_two_zpow_neg_add_one, mul_one]

end SpontaneousStochasticity.Classical
