module

public import SpontaneousStochasticity.Deductions.Selection.Occupations
public import SpontaneousStochasticity.Interfaces.Markov
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Measure.Portmanteau

/-! # Selection at one regular sample by stopped martingales -/

public section

namespace SpontaneousStochasticity.Deductions.Selection

open Filter Homogenization MarkovProcess MeasureTheory PathResults Set TopologicalSpace
open Interfaces.Gridselect Interfaces.Lpselect Interfaces.Tight SpontaneousStochasticity.Viscous
open scoped Distributions ENNReal NNReal Topology

noncomputable section

variable {d : ℕ} {γ : ℝ} {hd : 2 ≤ d} {hg : 0 < γ ∧ γ ≤ 1/32}
  {j : OmegaReg d γ}

/-- The fixed dyadic sequence from which the selected family is obtained. -/
@[expose] def dyadicViscosity (n : ℕ) : Ioi (0 : ℝ) :=
  ⟨(1 / 2 : ℝ) ^ n, pow_pos (by norm_num) n⟩

theorem dyadicViscosity_tendsto : Tendsto dyadicViscosity atTop zeroViscosity :=
  tendsto_zeroViscosity
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : 0 ≤ (1 / 2 : ℝ)) (by norm_num))

private theorem sequence_tight (hT : viscousTightFromCompacts hd hg j)
    {σ : ℕ → Ioi (0 : ℝ)} (hσ : ∀ n, (σ n).val ≤ 1)
    (B : Set (Vec d)) (hB : IsCompact B) :
    IsTightMeasureSet {μ | ∃ n, ∃ x ∈ B, μ = (livePathLawFor hd hg j (σ n) x).toMeasure} :=
  (hT B hB).subset fun _ ⟨n, x, hx, hμ⟩ => ⟨σ n, hσ n, x, hx, hμ⟩

private theorem sequence_limit (hv : viscousLawsStmt) (hs : PathResults.selectionStmt)
    (hu : stoppedUniquenessStmt) (hT : viscousTightFromCompacts hd hg j)
    {U : Potentials d}
    (hU : ∀ Q ∈ range (triadicCube d), ∀ a : ℝ, 0 < a → ∀ f : 𝓓(Q, ℝ),
      ∃ v, IsOccupationLimit (livePathLawFor hd hg j) Q a f v ∧
        (⇑v : Vec d → ℝ) = U Q a f)
    {L : Family d} (hL : ∀ x, solvesTests U x (L x))
    (σ : ℕ → Ioi (0 : ℝ)) (hσ : Tendsto σ atTop zeroViscosity) :
    (∀ (y : ℕ → Vec d) (x : Vec d), Tendsto y atTop (𝓝 x) →
      Tendsto (fun n => livePathLawFor hd hg j (σ n) (y n)) atTop (𝓝 (L x))) ∧
    (letI : MetricSpace (ContinuousPath (Vec d)) := metrizableSpaceMetric _
     ∀ B : Set (Vec d), IsCompact B → ∀ ε : ℝ, 0 < ε →
       ∀ᶠ n in atTop, ∀ x ∈ B,
         levyProkhorovDist (livePathLawFor hd hg j (σ n) x).toMeasure (L x).toMeasure < ε) := by
  have hσ₀ : Tendsto (fun n => (σ n).val) atTop (𝓝 (0 : ℝ)) :=
    (tendsto_comap_iff.mp hσ).mono_right nhdsWithin_le_nhds
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hσ₀.eventually_le_const zero_lt_one)
  have htail (n : ℕ) : (σ (n + N)).val ≤ 1 := hN _ (Nat.le_add_left _ _)
  have hshift := (tendsto_add_atTop_iff_nat N).mpr hσ
  obtain ⟨L', _, _, hm, _, huni, htests, _⟩ :=
    hs d hd _ _ U (selection_data hv hshift U hU (sequence_tight hT htail))
  have he : L' = L := funext fun x => hu d hd U x _ _ (htests x).1 (hL x)
  subst L'
  refine ⟨fun y x hy => (tendsto_add_atTop_iff_nat N).mp
    (hm (fun n => y (n + N)) x ((tendsto_add_atTop_iff_nat N).mpr hy)), ?_⟩
  intro B hB ε hε
  rw [← map_add_atTop_eq_nat N]
  exact huni B hB ε hε

private theorem farField_of_zeroViscosity {σ : ℕ → Ioi (0 : ℝ)}
    (hσ : Tendsto σ atTop zeroViscosity)
    (h : ∀ R : ℝ, 0 < R → ∀ T : ℝ≥0, 0 < T →
      Tendsto (fun x => limsup (fun ν =>
        (livePathLawFor hd hg j ν x).toMeasure (arrival R T)) zeroViscosity)
        (cocompact (Vec d)) (𝓝 0)) :
    farField (fun n => livePathLawFor hd hg j (σ n)) := by
  intro R hR T hT
  apply tendsto_const_nhds.squeeze (h R hR T hT) _ _
  · exact fun _ => bot_le
  · intro x
    exact hσ.limsup_comp_le_limsup
      (u := fun ν => (livePathLawFor hd hg j ν x).toMeasure (arrival R T))
      isCobounded_le_of_bot isBounded_le_of_top

/-- Proposition 2.7 at one sample, including the compact-uniform limit
and concentration at the initial point. -/
@[expose] def sampleSelectionUniformStmt : Prop :=
  ∀ (d : ℕ) (hd : 2 ≤ d) (γ : ℝ) (hg : 0 < γ ∧ γ ≤ 1/32) (j : OmegaReg d γ),
    killedResolventsConverge hd hg j → viscousTightFromCompacts hd hg j →
    let V := livePathLawFor hd hg j
    ∃ (L : Family d) (K : SubMarkovKernelSemigroup (Vec d)),
      isSelectedPathLaw hd hg j L ∧ selectedFromMovingStarts hd hg j L ∧
      Continuous L ∧ IsStrongMarkovPathFamily L K ∧
      (∀ x, Tendsto (fun p : Ioi (0 : ℝ) × Vec d => V p.1 p.2)
        (zeroViscosity ×ˢ 𝓝 x) (𝓝 (L x))) ∧
      ((∀ R : ℝ, 0 < R → ∀ T : ℝ≥0, 0 < T →
        Tendsto (fun x => limsup (fun ν => (V ν x).toMeasure (arrival R T))
          zeroViscosity) (cocompact (Vec d)) (𝓝 0)) → K.IsFellerKernelSemigroup) ∧
      Interfaces.Markov.selectedCompactUniform hd hg j L ∧
      (∀ x, (L x).toMeasure {w : ContinuousPath (Vec d) | w 0 = x} = 1)

/-- The compact-uniform clause of Lemma 7.5 for each viscosity sequence
implies the compact-uniform limit as viscosity tends to zero. -/
private theorem compactUniform_of_sequences {L : Family d}
    (h : ∀ (σ : ℕ → Ioi (0 : ℝ)), Tendsto σ atTop zeroViscosity →
      letI : MetricSpace (ContinuousPath (Vec d)) := metrizableSpaceMetric _
      ∀ B : Set (Vec d), IsCompact B → ∀ ε : ℝ, 0 < ε →
        ∀ᶠ n in atTop, ∀ x ∈ B,
          levyProkhorovDist (livePathLawFor hd hg j (σ n) x).toMeasure (L x).toMeasure < ε) :
    Interfaces.Markov.selectedCompactUniform hd hg j L := by
  intro B hB ε hε
  by_contra! hbad
  choose σ hσ x hx hdist using fun n : ℕ => hbad (1 / ((n : ℝ) + 1)) (by positivity)
  have ht : Tendsto σ atTop zeroViscosity := tendsto_zeroViscosity
    (tendsto_const_nhds.squeeze tendsto_one_div_add_atTop_nhds_zero_nat
      (fun n => (σ n).2.le) (fun n => (hσ n).le))
  obtain ⟨n, hn⟩ := (h σ ht B hB ε hε).exists
  exact (not_lt_of_ge (hdist n)) (hn (x n) (hx n))

/-- The selected laws start at their parameter by continuity of evaluation
at time zero and the closed-set inequality for weak convergence. -/
private theorem selected_starts (hv : viscousLawsStmt) {L : Family d}
    (hL : isSelectedPathLaw hd hg j L) (x : Vec d) :
    (L x).toMeasure {w : ContinuousPath (Vec d) | w 0 = x} = 1 := by
  let C := {w : ContinuousPath (Vec d) | w 0 = x}
  have hC : IsClosed C := isClosed_eq (ContinuousPath.continuous_eval 0) continuous_const
  have hmass (n : ℕ) : (livePathLawFor hd hg j (dyadicViscosity n) x).toMeasure C = 1 := by
    obtain ⟨K, hK⟩ := ((hv.2 d hd γ hg (dyadicViscosity n)).2 j).1.1
    exact hK.2.2.1 x
  have h := ProbabilityMeasure.limsup_measure_closed_le_of_tendsto
    ((hL x).comp dyadicViscosity_tendsto) hC
  change (limsup (fun n => (livePathLawFor hd hg j (dyadicViscosity n) x).toMeasure C) atTop) ≤
    (L x).toMeasure C at h
  simp only [hmass, limsup_const] at h
  exact le_antisymm prob_le_one h

/-- Proposition 2.7. The common limits of the centered killed resolvents and
compact-start tightness select a continuous strong Markov family. Convergence
holds jointly as viscosity tends to zero and the start tends to any given
point. The far-field bound gives the Feller property. -/
theorem sampleSelectionUniform (hv : viscousLawsStmt) (hs : PathResults.selectionStmt)
    (_hm : occupationMartingaleStmt) (hu : stoppedUniquenessStmt) : sampleSelectionUniformStmt := by
  intro d hd γ hg j hR hT
  obtain ⟨U, hU⟩ := sample_potentials hv hR
  have hle (n : ℕ) : (dyadicViscosity n).val ≤ 1 :=
    pow_le_one₀ (by norm_num) (by norm_num)
  obtain ⟨L, K, hK, _, hc, _, htests, _, hF⟩ :=
    hs d hd _ _ U (selection_data hv dyadicViscosity_tendsto U hU (sequence_tight hT hle))
  have hjoint (x : Vec d) :
      Tendsto (fun p : Ioi (0 : ℝ) × Vec d => livePathLawFor hd hg j p.1 p.2)
        (zeroViscosity ×ˢ 𝓝 x) (𝓝 (L x)) := by
    apply tendsto_of_seq_tendsto
    intro p hp
    obtain ⟨hν, hx⟩ := tendsto_prod_iff'.mp hp
    exact (sequence_limit hv hs hu hT hU (fun x => (htests x).1) _ hν).1 _ x hx
  have hfixed : isSelectedPathLaw hd hg j L := fun x =>
    (hjoint x).comp (tendsto_id.prodMk tendsto_const_nhds)
  refine ⟨L, K, hfixed, ?_, hc, hK, hjoint,
    fun h => hF (farField_of_zeroViscosity dyadicViscosity_tendsto h),
    compactUniform_of_sequences (fun σ hσ =>
      (sequence_limit hv hs hu hT hU (fun x => (htests x).1) σ hσ).2),
    selected_starts hv hfixed⟩
  intro x y σ hy _ hσ
  exact (hjoint x).comp ((tendsto_zeroViscosity hσ).prodMk hy)

/-- The fixed-start and moving-start conclusions of Proposition 2.7. -/
theorem sampleSelection_of_uniform (h : sampleSelectionUniformStmt) : sampleSelectionStmt := by
  intro d hd γ hg j hR hT
  obtain ⟨L, K, hf, hm, hc, hK, hjoint, hF, _, _⟩ := h d hd γ hg j hR hT
  exact ⟨L, K, hf, hm, hc, hK, hjoint, hF⟩

/-- Proposition 2.7 in the fixed-start and moving-start formulation. -/
theorem sampleSelection (hv : viscousLawsStmt) (hs : PathResults.selectionStmt)
    (hm : occupationMartingaleStmt) (hu : stoppedUniquenessStmt) : sampleSelectionStmt :=
  sampleSelection_of_uniform (sampleSelectionUniform hv hs hm hu)

end

end SpontaneousStochasticity.Deductions.Selection
