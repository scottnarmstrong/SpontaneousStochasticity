module

public import SpontaneousStochasticity.Deductions.Viscosity.Selection

/-! # Joint continuity and measurability of the selected laws -/

public section

namespace SpontaneousStochasticity.Deductions.Viscosity

open Filter Homogenization MarkovProcess MeasureTheory PathResults Set TopologicalSpace
open scoped ENNReal NNReal Topology Matrix.Norms.Elementwise

variable {d : ℕ} {γ : ℝ} {hg : 0 < γ ∧ γ ≤ 1/32} {j : OmegaReg d γ}

theorem controlled_subseq {H : ℕ → Yaglom.SmoothStream d}
    (hH : Controlled H (anchoredStream hg j)) {m : ℕ → ℕ} (hm : StrictMono m) :
    Controlled (H ∘ m) (anchoredStream hg j) := by
  obtain ⟨hl, C, hC, hbound⟩ := hH
  refine ⟨?_, C, hC, fun n => hbound (m n)⟩
  intro u hu x
  obtain ⟨t, ht, he⟩ := hl u hu x
  exact ⟨t, ht, hm.tendsto_atTop.eventually he⟩

/-- A diagonal through converging approximations can be taken at strictly
increasing indices. -/
theorem diagonal {X : Type*} [MetricSpace X] {W : ℕ → ℕ → X}
    {L : ℕ → X} (h : ∀ k, Tendsto (W k) atTop (𝓝 (L k))) :
    ∃ m : ℕ → ℕ, StrictMono m ∧
      Tendsto (fun k => dist (W k (m k)) (L k)) atTop (𝓝 0) := by
  have he (k : ℕ) : ∃ N : ℕ, ∀ n ≥ N, dist (W k n) (L k) < (1 : ℝ) / (k + 1) := by
    exact Metric.tendsto_atTop.mp (h k) _ (by positivity)
  choose N hN using he
  let m : ℕ → ℕ := fun k => Nat.rec (N 0) (fun k i => max (N (k+1)) (i+1)) k
  have hNm (k : ℕ) : N k ≤ m k := by
    cases k <;> simp [m]
  refine ⟨m, strictMono_nat_of_lt_succ (fun k => ?_), ?_⟩
  · exact lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_right _ _)
  · apply squeeze_zero (fun k => dist_nonneg) (fun k => (hN k _ (hNm k)).le)
    exact tendsto_one_div_add_atTop_nhds_zero_nat

/-- The diagonal application of Proposition 7.8, Step 4, yields continuity
in viscosity and starting point jointly. -/
theorem joint_continuous (hd : 2 ≤ d) (hs : smoothSelectionDataStmt)
    (hsel : PathResults.selectionStmt) (hm : occupationMartingaleStmt)
    (hu : stoppedUniquenessStmt) {H : ℕ → Yaglom.SmoothStream d}
    (hH : Controlled H (anchoredStream hg j))
    {V : Ioi (0 : ℝ) → ℕ → Family d} {L : Ioi (0 : ℝ) → Family d}
    (hV : ∀ ν n, markovFamily (V ν n) ∧ SmoothOccupations (H n) ν (V ν n))
    (hL : ∀ ν, Selected (hg := hg) (j := j) ν (V ν) (L ν)) :
    Continuous (Function.uncurry L) := by
  let : MetricSpace (PathLaw d) := metrizableSpaceMetric _
  apply continuous_iff_seqContinuous.mpr
  intro p q hp
  have hν : Tendsto (fun k => (p k).1) atTop (𝓝 q.1) :=
    continuous_fst.continuousAt.tendsto.comp hp
  have hx : Tendsto (fun k => (p k).2) atTop (𝓝 q.2) :=
    continuous_snd.continuousAt.tendsto.comp hp
  obtain ⟨m, hmono, hdist⟩ := diagonal (W := fun k n => V (p k).1 n (p k).2)
    (L := fun k => L (p k).1 (p k).2)
    (fun k => (hL (p k).1).2.1 _ _ tendsto_const_nhds)
  obtain ⟨R, hR⟩ := select hd hs hsel hm hu (H ∘ m) (controlled_subseq hH hmono)
    (fun k => (p k).1) hν (fun k => V (p k).1 (m k)) (fun k => hV _ _)
  have he := selected_unique (hL q.1) hR
  have hlim := hR.2.1 _ _ hx
  rw [he] at hlim
  exact hlim.congr_dist hdist

end SpontaneousStochasticity.Deductions.Viscosity
