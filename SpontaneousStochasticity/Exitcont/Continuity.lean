module

public import SpontaneousStochasticity.Statements.Defs.OpenCube
public import SpontaneousStochasticity.Statements.Defs.PathLaw
public import MarkovProcess.Path.ExitTime
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Topology.Order.LiminfLimsup
import Mathlib.Topology.Order.Monotone

/-! # Exit and stopping at concentric open cubes -/

public section

open Set Filter MeasureTheory MarkovProcess
open scoped ENNReal NNReal Topology

namespace SpontaneousStochasticity.Exitcont

variable {d : ℕ}

local notation "Path" => ContinuousPath (Homogenization.Vec d)
local notation "τ" => ContinuousPath.exitTime

private theorem isOpen_cube_pairs (z : Homogenization.Vec d) :
    IsOpen {p : ℝ × Homogenization.Vec d | p.2 ∈ openCube z p.1} := by
  have heq : {p : ℝ × Homogenization.Vec d | p.2 ∈ openCube z p.1} =
      ⋂ i : Fin d, {p | z i - p.1 / 2 < p.2 i ∧ p.2 i < z i + p.1 / 2} := by
    ext p
    simp [openCube]
  rw [heq]
  apply isOpen_iInter_of_finite
  intro i
  have hl : Continuous (fun p : ℝ × Homogenization.Vec d => z i - p.1 / 2) := by fun_prop
  have hu : Continuous (fun p : ℝ × Homogenization.Vec d => z i + p.1 / 2) := by fun_prop
  have he : Continuous (fun p : ℝ × Homogenization.Vec d => p.2 i) := by fun_prop
  exact (isOpen_lt hl he).inter (isOpen_lt he hu)

private theorem isOpen_exit_superlevel (z : Homogenization.Vec d) (t : ℝ≥0) :
    IsOpen {p : ℝ × Path | (t : ℝ≥0∞) < τ (openCube z p.1) p.2} := by
  have hcube (r : ℝ) : IsOpen (openCube z r) :=
    (isOpen_cube_pairs z).preimage (continuous_const.prodMk continuous_id)
  have htest (p : ℝ × Path) :
      (t : ℝ≥0∞) < τ (openCube z p.1) p.2 ↔ ∀ s ∈ Iic t, p.2 s ∈ openCube z p.1 := by
    rw [← not_le, ContinuousPath.exitTime_le_iff_mem_hitsSetBy _ (hcube p.1)]
    change (¬ ∃ s : Iic t, p.2 s ∉ openCube z p.1) ↔ _
    simp
  rw [isOpen_iff_mem_nhds]
  intro p hp
  have hcompact : IsCompact (Iic t) := by
    rw [← Icc_bot]
    exact isCompact_Icc
  have hopen : IsOpen {q : (ℝ × Path) × ℝ≥0 | q.1.2 q.2 ∈ openCube z q.1.1} :=
    (isOpen_cube_pairs z).preimage (show Continuous
      (fun q : (ℝ × Path) × ℝ≥0 => (q.1.1, q.1.2 q.2)) by fun_prop)
  have hev : ∀ᶠ q : ℝ × Path in 𝓝 p, ∀ s ∈ Iic t, q.2 s ∈ openCube z q.1 :=
    hcompact.eventually_forall_of_forall_eventually fun s hs =>
      IsOpen.mem_nhds (x := (p, s)) hopen ((htest p).mp hp s hs)
  exact hev.mono fun q hq => (htest q).mpr hq

/-- Exit times are jointly Borel in cube side and path. -/
theorem measurable_cube_exitTime (z : Homogenization.Vec d) :
    Measurable (fun p : ℝ × Path => τ (openCube z p.1) p.2) := by
  apply measurable_of_Ioi
  intro t
  induction t using ENNReal.recTopCoe with
  | top => simp only [Ioi_top, preimage_empty, MeasurableSet.empty]
  | coe t => exact (isOpen_exit_superlevel z t).measurableSet

/-- A larger side gives a later exit, including when there is no exit. -/
theorem monotone_cube_exitTime (z : Homogenization.Vec d) (ω : Path) :
    Monotone (fun r : ℝ => τ (openCube z r) ω) := by
  intro a b hab
  unfold ContinuousPath.exitTime
  apply sInf_le_sInf
  rintro _ ⟨t, rfl, ht⟩
  refine ⟨t, rfl, fun ha => ht ?_⟩
  intro i hi
  obtain ⟨hl, hu⟩ := ha i hi
  exact ⟨by linarith only [hl, hab], by linarith only [hu, hab]⟩

private theorem exists_coe_between {a b : ℝ≥0∞} (h : a < b) :
    ∃ t : ℝ≥0, a < (t : ℝ≥0∞) ∧ (t : ℝ≥0∞) < b := by
  obtain ⟨c, hac, hcb⟩ := exists_between h
  have hc : c ≠ ⊤ := ne_top_of_lt hcb
  exact ⟨c.toNNReal, by rwa [ENNReal.coe_toNNReal hc], by rwa [ENNReal.coe_toNNReal hc]⟩

private theorem eventually_cube_exitTime_gt (z : Homogenization.Vec d)
    {p : ℝ × Path} {a : ℝ≥0∞} (ha : a < τ (openCube z p.1) p.2) :
    ∀ᶠ q in 𝓝 p, a < τ (openCube z q.1) q.2 := by
  obtain ⟨t, hat, ht⟩ := exists_coe_between ha
  have hev : ∀ᶠ q : ℝ × Path in 𝓝 p, (t : ℝ≥0∞) < τ (openCube z q.1) q.2 :=
    (isOpen_exit_superlevel z t).mem_nhds ht
  exact hev.mono fun _ h => hat.trans h

/-- Exit times are left-continuous in cube side, including at infinite exit times. -/
theorem continuousWithinAt_cube_exitTime_left (z : Homogenization.Vec d) (ω : Path) (r : ℝ) :
    ContinuousWithinAt (fun s : ℝ => τ (openCube z s) ω) (Iio r) r := by
  apply tendsto_order.2
  constructor
  · intro a ha
    exact ((continuous_id.prodMk continuous_const).continuousAt.tendsto.eventually
      (eventually_cube_exitTime_gt z (p := (r, ω)) ha)).filter_mono nhdsWithin_le_nhds
  · intro a ha
    have hev : ∀ᶠ s in 𝓝[<] r, s < r := self_mem_nhdsWithin
    exact hev.mono fun s hs => (monotone_cube_exitTime z ω hs.le).trans_lt ha

/-- The exit time at a positive side is the supremum over smaller positive rational sides. -/
theorem cube_exitTime_eq_iSup_rat_lt (z : Homogenization.Vec d) (ω : Path)
    {r : ℝ} (hr : 0 < r) :
    τ (openCube z r) ω =
      ⨆ q : ℚ, ⨆ _ : 0 < (q : ℝ) ∧ (q : ℝ) < r, τ (openCube z q) ω := by
  apply le_antisymm
  · apply le_of_forall_lt
    intro a ha
    have h := (tendsto_order.1 (continuousWithinAt_cube_exitTime_left z ω r)).1 a ha
    obtain ⟨s, has, hs⟩ := (h.and (self_mem_nhdsWithin (s := Iio r))).exists
    obtain ⟨q, hq, hqr⟩ := exists_rat_btwn (max_lt hr (show s < r from hs))
    have hsq := (le_max_right 0 s).trans_lt hq
    have h0q := (le_max_left 0 s).trans_lt hq
    exact has.trans_le ((monotone_cube_exitTime z ω hsq.le).trans
      (le_iSup_of_le q (le_iSup_of_le ⟨h0q, hqr⟩ le_rfl)))
  · exact iSup_le fun q => iSup_le fun hq => monotone_cube_exitTime z ω hq.2.le

private theorem eventually_exit_ge_smaller (z : Homogenization.Vec d)
    {ω : Path} {r' r : ℝ} (hr : r' ≤ r) {a : ℝ≥0∞}
    (ha : a < τ (openCube z r') ω) :
    ∀ᶠ η in 𝓝 ω, a < τ (openCube z r) η :=
  (continuous_const.prodMk continuous_id).continuousAt.tendsto.eventually
    (eventually_cube_exitTime_gt z (p := (r, ω))
      (ha.trans_le (monotone_cube_exitTime z ω hr)))

private theorem eventually_exit_le_larger (z : Homogenization.Vec d)
    {ω : Path} {r r' : ℝ} (hr : r < r') :
    ∀ᶠ η in 𝓝 ω, τ (openCube z r) η ≤ τ (openCube z r') ω := by
  by_cases htop : τ (openCube z r') ω = ⊤
  · exact Eventually.of_forall fun η => htop ▸ le_top (a := τ (openCube z r) η)
  let t := (τ (openCube z r') ω).toNNReal
  have ht : (t : ℝ≥0∞) = τ (openCube z r') ω := ENNReal.coe_toNNReal htop
  have hopen : IsOpen (openCube z r') :=
    (isOpen_cube_pairs z).preimage (continuous_const.prodMk continuous_id)
  obtain ⟨s, hs⟩ := (ContinuousPath.exitTime_le_iff_mem_hitsSetBy _ hopen t ω).mp ht.ge
  change ω s ∉ openCube z r' at hs
  let K := Set.pi Set.univ (fun i => Icc (z i - r / 2) (z i + r / 2))
  have hK : IsClosed K := isClosed_set_pi fun _ _ => isClosed_Icc
  have hsK : ω s ∈ Kᶜ := by
    intro h
    apply hs
    intro i hi
    obtain ⟨hl, hu⟩ := h i hi
    exact ⟨by linarith only [hl, hr], by linarith only [hu, hr]⟩
  have hev := (continuous_eval_const (s : ℝ≥0)).continuousAt.tendsto.eventually
    (hK.isOpen_compl.mem_nhds hsK)
  filter_upwards [hev] with η hη
  have hn : η s ∉ openCube z r := fun h => hη fun i hi => ⟨(h i hi).1.le, (h i hi).2.le⟩
  rw [← ht]
  exact (ContinuousPath.exitTime_le_of_notMem _ _ s hn).trans (ENNReal.coe_le_coe.mpr s.property)

/-- The exit-time sandwich under locally uniform convergence (the compact-open topology). -/
theorem cube_exitTime_sandwich (z : Homogenization.Vec d) {ω : Path}
    {ωn : ℕ → Path} (h : Tendsto ωn atTop (𝓝 ω)) {r' r r'' : ℝ}
    (hl : r' < r) (hu : r < r'') :
    τ (openCube z r') ω ≤ liminf (fun n => τ (openCube z r) (ωn n)) atTop ∧
    liminf (fun n => τ (openCube z r) (ωn n)) atTop ≤
      limsup (fun n => τ (openCube z r) (ωn n)) atTop ∧
    limsup (fun n => τ (openCube z r) (ωn n)) atTop ≤ τ (openCube z r'') ω := by
  refine ⟨le_of_forall_lt fun a ha => ?_, liminf_le_limsup, ?_⟩
  · obtain ⟨b, hab, hb⟩ := exists_between ha
    exact hab.trans_le (le_liminf_of_le (by isBoundedDefault)
      ((h.eventually (eventually_exit_ge_smaller z hl.le hb)).mono fun _ hn => hn.le))
  · exact limsup_le_of_le (by isBoundedDefault) (h.eventually (eventually_exit_le_larger z hu))

private noncomputable def rightExit (z : Homogenization.Vec d) (p : ℝ × Path) : ℝ≥0∞ :=
  ⨅ q : ℚ, if p.1 < (q : ℝ) then τ (openCube z q) p.2 else ⊤

private theorem measurable_rightExit (z : Homogenization.Vec d) :
    Measurable (rightExit z) := by
  classical
  unfold rightExit
  apply Measurable.iInf
  intro q
  exact ((measurable_cube_exitTime z).comp (measurable_const.prodMk measurable_snd)).ite
    (measurableSet_lt measurable_fst measurable_const) measurable_const

private theorem exit_le_rightExit (z : Homogenization.Vec d) (p : ℝ × Path) :
    τ (openCube z p.1) p.2 ≤ rightExit z p := by
  refine le_iInf fun q => ?_
  split_ifs with h
  · exact monotone_cube_exitTime z p.2 h.le
  · exact le_top

private theorem exists_rat_exit_lt (z : Homogenization.Vec d) {p : ℝ × Path}
    {a : ℝ≥0∞} (h : rightExit z p < a) :
    ∃ q : ℚ, p.1 < (q : ℝ) ∧ τ (openCube z q) p.2 < a := by
  obtain ⟨q, hq⟩ := iInf_lt_iff.mp h
  split_ifs at hq with hside
  · exact ⟨q, hside, hq⟩
  · exact (not_lt_of_ge le_top hq).elim

private theorem continuousAt_side_of_eq (z : Homogenization.Vec d) {p : ℝ × Path}
    (h : rightExit z p = τ (openCube z p.1) p.2) :
    ContinuousAt (fun r : ℝ => τ (openCube z r) p.2) p.1 := by
  apply tendsto_order.2
  constructor
  · intro a ha
    exact (continuous_id.prodMk continuous_const).continuousAt.tendsto.eventually
      (eventually_cube_exitTime_gt z (p := p) ha)
  · intro a ha
    obtain ⟨q, hrq, hq⟩ := exists_rat_exit_lt z (h.trans_lt ha)
    have hev : ∀ᶠ r : ℝ in 𝓝 p.1, r < (q : ℝ) := Iio_mem_nhds hrq
    exact hev.mono fun r hr => (monotone_cube_exitTime z p.2 hr.le).trans_lt hq

private theorem rightExit_eq_of_continuousAt_side (z : Homogenization.Vec d) {p : ℝ × Path}
    (h : ContinuousAt (fun r : ℝ => τ (openCube z r) p.2) p.1) :
    rightExit z p = τ (openCube z p.1) p.2 := by
  refine le_antisymm (le_of_forall_gt fun a ha => ?_) (exit_le_rightExit z p)
  have he : ∀ᶠ r : ℝ in 𝓝[>] p.1, τ (openCube z r) p.2 < a :=
    ((tendsto_order.1 h).2 a ha).filter_mono nhdsWithin_le_nhds
  obtain ⟨r, hr, hp⟩ := (he.and (self_mem_nhdsWithin (s := Ioi p.1))).exists
  obtain ⟨q, hpq, hqr⟩ := exists_rat_btwn (show p.1 < r from hp)
  calc
    rightExit z p ≤ τ (openCube z q) p.2 := by
      exact iInf_le_of_le q (by rw [ite_eq_left hpq])
    _ ≤ τ (openCube z r) p.2 := monotone_cube_exitTime z p.2 hqr.le
    _ < a := hr

/-- The discontinuity set of the exit-time function in the side variable is jointly Borel. -/
theorem measurableSet_cube_exitTime_jumps (z : Homogenization.Vec d) :
    MeasurableSet {p : ℝ × Path |
      ¬ ContinuousAt (fun r : ℝ => τ (openCube z r) p.2) p.1} := by
  have heq : {p : ℝ × Path | ¬ ContinuousAt (fun r : ℝ => τ (openCube z r) p.2) p.1} =
      {p : ℝ × Path | τ (openCube z p.1) p.2 < rightExit z p} := by
    ext p
    change (¬ ContinuousAt (fun r : ℝ => τ (openCube z r) p.2) p.1) ↔
      τ (openCube z p.1) p.2 < rightExit z p
    rw [lt_iff_not_ge]
    exact not_congr ⟨fun h => (rightExit_eq_of_continuousAt_side z h).le,
      fun h => continuousAt_side_of_eq z (le_antisymm h (exit_le_rightExit z p))⟩
  rw [heq]
  exact measurableSet_lt (measurable_cube_exitTime z) (measurable_rightExit z)

/-- For each fixed path the side function has at most countably many discontinuities. -/
theorem countable_cube_exitTime_jumps (z : Homogenization.Vec d) (ω : Path) :
    {r : ℝ | ¬ ContinuousAt (fun s : ℝ => τ (openCube z s) ω) r}.Countable :=
  (monotone_cube_exitTime z ω).countable_not_continuousAt

/-- Almost every side is a continuity point of the side function for almost every path. -/
theorem ae_cube_exitTime_no_jump (Q : PathLaw d) (z : Homogenization.Vec d) :
    ∀ᵐ r : ℝ ∂volume, ∀ᵐ ω ∂(Q : Measure Path),
      ContinuousAt (fun s : ℝ => τ (openCube z s) ω) r := by
  have hm : MeasurableSet {p : ℝ × Path |
      ContinuousAt (fun s : ℝ => τ (openCube z s) p.2) p.1} := by
    simpa only [compl_ofPred, not_not] using (measurableSet_cube_exitTime_jumps z).compl
  apply (Measure.ae_ae_comm hm).2
  exact Eventually.of_forall fun ω => ae_iff.mpr ((countable_cube_exitTime_jumps z ω).measure_zero volume)

/-- The exit time is continuous in the path at any side without a jump. -/
theorem continuousAt_cube_exitTime_of_no_jump (z : Homogenization.Vec d)
    {r : ℝ} {ω : Path}
    (h : ContinuousAt (fun s : ℝ => τ (openCube z s) ω) r) :
    ContinuousAt (τ (openCube z r)) ω := by
  have heq := rightExit_eq_of_continuousAt_side z (p := (r, ω)) h
  apply tendsto_order.2
  constructor
  · intro a ha
    exact eventually_exit_ge_smaller z le_rfl ha
  · intro a ha
    obtain ⟨q, hrq, hq⟩ := exists_rat_exit_lt z (heq.trans_lt ha)
    exact (eventually_exit_le_larger z hrq).mono fun _ ht => ht.trans_lt hq

/-- Stop at a deterministic extended time, with infinite time leaving the path intact. -/
@[expose] noncomputable def stopPathAtExtendedTime (p : ℝ≥0∞ × Path) : Path :=
  ⟨fun t => p.2 (min (t : ℝ≥0∞) p.1).toNNReal,
    p.2.continuous.comp (continuous_iff_continuousAt.mpr fun t =>
      (ENNReal.tendsto_toNNReal (ne_top_of_le_ne_top ENNReal.coe_ne_top (min_le_left _ _))).comp
        ((ENNReal.continuous_coe.continuousAt (x := t)).min continuousAt_const))⟩

private theorem continuous_stopAtExtended : Continuous (stopPathAtExtendedTime (d := d)) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  have hc : Continuous (fun p : (ℝ≥0∞ × Path) × ℝ≥0 => min (p.2 : ℝ≥0∞) p.1.1) :=
    (ENNReal.continuous_coe.comp continuous_snd).min (continuous_fst.comp continuous_fst)
  have ht : Continuous (fun p : (ℝ≥0∞ × Path) × ℝ≥0 =>
      (min (p.2 : ℝ≥0∞) p.1.1).toNNReal) :=
    continuous_iff_continuousAt.mpr fun p =>
      (ENNReal.tendsto_toNNReal (ne_top_of_le_ne_top ENNReal.coe_ne_top (min_le_left _ _))).comp
        (hc.continuousAt (x := p))
  change Continuous (fun p : (ℝ≥0∞ × Path) × ℝ≥0 =>
    p.1.2 (min (p.2 : ℝ≥0∞) p.1.1).toNNReal)
  exact continuous_eval.comp ((continuous_snd.comp continuous_fst).prodMk ht)

/-- The path stopped at its first exit from the open cube. -/
@[expose] noncomputable def cubeStoppedPath (z : Homogenization.Vec d) (r : ℝ)
    (ω : Path) : Path :=
  stopPathAtExtendedTime (ContinuousPath.exitTimeTop (openCube z r) ω, ω)

/-- At each time the stopped path evaluates the original path at the clamped time. -/
theorem cubeStoppedPath_apply (z : Homogenization.Vec d) (r : ℝ) (ω : Path) (t : ℝ≥0) :
    cubeStoppedPath z r ω t = ω (min (t : ℝ≥0∞) (τ (openCube z r) ω)).toNNReal :=
  rfl

/-- Stopping at the cube exit preserves continuity at a point of exit-time continuity. -/
theorem continuousAt_cubeStoppedPath (z : Homogenization.Vec d) {r : ℝ} {ω : Path}
    (h : ContinuousAt (τ (openCube z r)) ω) :
    ContinuousAt (cubeStoppedPath z r) ω :=
  continuous_stopAtExtended.continuousAt.comp (h.prodMk continuousAt_id)

/-- Approaching a side from below gives locally uniform convergence of the stopped paths. -/
theorem continuousWithinAt_cubeStoppedPath_left (z : Homogenization.Vec d)
    (ω : Path) (r : ℝ) :
    ContinuousWithinAt (fun s : ℝ => cubeStoppedPath z s ω) (Iio r) r :=
  continuous_stopAtExtended.continuousAt.tendsto.comp
    ((continuousWithinAt_cube_exitTime_left z ω r).tendsto.prodMk_nhds tendsto_const_nhds)

/-- The stopped path is Borel in cube side and path. -/
theorem measurable_cubeStoppedPath (z : Homogenization.Vec d) :
    Measurable (fun p : ℝ × Path => cubeStoppedPath z p.1 p.2) :=
  continuous_stopAtExtended.measurable.comp ((measurable_cube_exitTime z).prodMk measurable_snd)

/-- Lemma 7.4: for almost every side length, the exit time and the stopped path are continuous at
almost every path. -/
theorem ae_continuousAt_cube_exitTime_and_stop (Q : PathLaw d) (z : Homogenization.Vec d) :
    ∀ᵐ r : ℝ ∂volume.restrict (Ioi 0), ∀ᵐ ω ∂(Q : Measure Path),
      ContinuousAt (τ (openCube z r)) ω ∧ ContinuousAt (cubeStoppedPath z r) ω := by
  filter_upwards [(ae_cube_exitTime_no_jump Q z).filter_mono
    (ae_mono Measure.restrict_le_self)] with r hr
  filter_upwards [hr] with ω h
  have hc := continuousAt_cube_exitTime_of_no_jump z h
  exact ⟨hc, continuousAt_cubeStoppedPath z hc⟩

end SpontaneousStochasticity.Exitcont
