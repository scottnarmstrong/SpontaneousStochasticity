module

public import SpontaneousStochasticity.Deductions.Occupation.Fixed
public import SpontaneousStochasticity.Interfaces.Occupation
import SpontaneousStochasticity.PathResults.StoppedLimit.Potentials
import SpontaneousStochasticity.LimitSelection.ViscousIterate
public import SpontaneousStochasticity.LimitSelection.CubeData
import SpontaneousStochasticity.SelectionGrid.CubeLimits
import SpontaneousStochasticity.Closed.EventSupport
import SpontaneousStochasticity.Resolvent.Killed.Stream
import Mathlib.Topology.TietzeExtension

/-! # Closed cube convergence and identification of the killed potential -/

public section

namespace SpontaneousStochasticity.Deductions.Occupation

open SpontaneousStochasticity.PathResults
open Filter Homogenization MarkovProcess MeasureTheory Set TopologicalSpace
open Viscous LimitSelection Resolvent Interfaces.Gridselect Interfaces.Lpselect
open scoped BoundedContinuousFunction NNReal ENNReal Distributions Topology

noncomputable section

variable {d : ℕ} [NeZero d] {γ : ℝ} (hd : 2 ≤ d) (hg : 0 < γ ∧ γ ≤ 1/32)
  (j : OmegaReg d γ) (M : ℕ+) (a : Ioi (0 : ℝ))

local notation "Q" => triadicCube d M
local notation "r" => ((3 : ℝ) ^ M.val)
local notation "Y" => closure (Q : Set (Vec d))
local notation "F" => comap (Subtype.val : Ioi (0 : ℝ) → ℝ) (𝓝[>] (0 : ℝ))

/-- The positive-viscosity occupation on the closed cube, including its boundary. -/
theorem viscous_values (ν : Ioi (0 : ℝ)) {L : Family d} (hL : IsViscousPathFamily hg j ν L)
    (f : C(Vec d, ℝ)) (hz : ∀ y ∉ Q, f y = 0)
    (load : KilledBoundedLoad (openCube (0 : Vec d) r))
    (hl : load.1 =ᵐ[volume.restrict (openCube 0 r)] extendCubeDatum (openCube 0 r)
      (restrictCubeContinuous 0 r f)) :
    ∃ v : C(Vec d, ℝ), (∀ y, v y = ∫ w, occupationIntegral Q a f w ∂(L y).toMeasure) ∧
      killedIteratedResolventRep hd hg j 0 (pow_pos zero_lt_three M.val) ν a load [] =
        v.restrict Y := by
  let g := restrictCubeContinuous (0 : Vec d) r f
  have hr := pow_pos (show (0 : ℝ) < 3 by norm_num) M.val
  let v := viscousCubeRep hg j ν hd 0 hr a a.property.le _
    (measurable_extendCubeDatum _ _ g) (abs_extendCubeDatum_le_norm _ _ g)
  refine ⟨v, ?_, selection_killedRep_eq_viscousCubeRep hd hg j ν 0 hr a load g hl⟩
  intro y
  have he : extendCubeDatum (openCube 0 r) g = ⇑f := by
    classical
    funext x
    rw [extendCubeDatum_apply]
    split
    · rfl
    · exact (hz x (by assumption)).symm
  by_cases hy : y ∈ openCube (0 : Vec d) r
  · exact (viscousCubeRep_eq_competitor_occupation hd hL 0 hr a a.property.le g hy).trans
      (by unfold cubeOccupation; rw [he]; rfl)
  · rw [show v y = 0 from (viscousCubeRep_spec hg j ν hd 0 hr a a.property.le _
        (measurable_extendCubeDatum _ _ g) (abs_extendCubeDatum_le_norm _ _ g)).1 y hy]
    symm
    apply integral_eq_zero_of_ae
    filter_upwards [SpontaneousStochasticity.PathResults.StoppedLimit.start_ae ((restart hL).2.1 y)] with w hw
    have ht : ContinuousPath.exitTime (Q : Set _) w = 0 :=
      nonpos_iff_eq_zero.mp (ContinuousPath.exitTime_le_of_notMem _ w 0 (by rw [hw]; exact hy))
    simp [occupationIntegral, ht]

/-- The selected fixed-start occupation is the limit of viscous occupations
whenever the smooth potentials converge uniformly on the closed cube. -/
theorem identify (hv : viscousLawsStmt) (ho : occupationMartingaleStmt)
    {L : Family d} (hL : isSelectedPathLaw hd hg j L)
    (h : ∀ f : 𝓓(Q, ℝ), ∃ u : C(Y, ℝ),
      Tendsto (fun ν : Ioi (0 : ℝ) => killedIteratedResolventRep hd hg j 0
        (pow_pos zero_lt_three M.val) ν a
        (selectionCubeLoad 0 r (restrictCubeContinuous 0 r ⟨⇑f, f.continuous⟩)) []) F (𝓝 u))
    (x : Vec d) (f : C(Vec d, ℝ)) (hz : ∀ y ∉ Q, f y = 0)
    {ν : ℕ → Ioi (0 : ℝ)} (hν : Tendsto ν atTop F) :
    Tendsto (fun n => ∫ w, occupationIntegral Q a f w
      ∂(livePathLawFor hd hg j (ν n) x).toMeasure) atTop
      (𝓝 (∫ w, occupationIntegral Q a f w ∂(L x).toMeasure)) := by
  let V (n : ℕ) := livePathLawFor hd hg j (ν n)
  have hV (n : ℕ) : IsViscousPathFamily hg j (ν n) (V n) := (hv.2 d hd γ hg (ν n)).2 j |>.1
  have hk : HasCompactSupport f := by
    apply (viscousCube_domain (0 : Vec d) r).isBoundedDomain.isBounded.isCompact_closure.of_isClosed_subset
      (isClosed_tsupport _)
    exact closure_mono fun y hy => by_contra fun hn => hy (hz y hn)
  refine density_transfer (L x) (fun n => V n x) a.property ?_ f hk hz
  intro g
  obtain ⟨u, hu⟩ := h g
  let φ : C(Vec d, ℝ) := ⟨⇑g, g.continuous⟩
  let load := selectionCubeLoad (0 : Vec d) r (restrictCubeContinuous 0 r φ)
  choose v he hrep using fun n => viscous_values hd hg j M a (ν n) (hV n) φ
    (fun y hy => image_eq_zero_of_notMem_tsupport fun hy' => hy (g.tsupport_subset hy'))
    load (selectionCubeLoad_ae _ _ _)
  obtain ⟨U, hU⟩ := ContinuousMap.exists_restrict_eq (s := Y) isClosed_closure u
  have heq (n : ℕ) : occupation (V n) Q a g = ⇑(v n) := funext fun y => (he n y).symm
  refine fixed_tests ho hd (fun n => restart (hV n)) ((hL x).comp hν)
    ⟨0, r, by positivity, rfl⟩ a.property g U (fun n => by rw [heq]; exact (v n).continuous.continuousOn) ?_
  let : CompactSpace Y := isCompact_iff_compactSpace.mp
    (viscousCube_domain (0 : Vec d) r).isBoundedDomain.isBounded.isCompact_closure
  have H : Tendsto (fun n => (v n).restrict Y) atTop (𝓝 (U.restrict Y)) := by
    rw [hU]
    exact (hu.comp hν).congr hrep
  simp_rw [heq]
  rw [tendstoUniformlyOn_iff_tendstoUniformly_comp_coe]
  exact ContinuousMap.tendsto_iff_tendstoUniformly.mp H

/-- Lemma 7.5(iii) applies to any converging sequence of positive viscosities. -/
theorem pointwise_limit (hv : viscousLawsStmt) (ho : occupationMartingaleStmt)
    {L : Family d} (hL : isSelectedPathLaw hd hg j L)
    (h : ∀ f : C(Vec d, ℝ), ∃! u, isZeroKilledResolvent hd hg j 0
      (pow_pos zero_lt_three M.val) a (restrictCubeContinuous 0 r f) u)
    (x : Vec d) (hx : x ∈ Q) (f : C(Vec d, ℝ)) (hz : ∀ y ∉ Q, f y = 0)
    (u : C(Vec d, ℝ)) (hu : isZeroKilledResolvent hd hg j 0
      (pow_pos zero_lt_three M.val) a (restrictCubeContinuous 0 r f) u) :
    u x = ∫ w, occupationIntegral Q a f w ∂(L x).toMeasure := by
  have : NeBot F := Closed.closedCube_positiveViscosity_neBot
  obtain ⟨ν, hν⟩ := exists_seq_tendsto F
  have hs (g : 𝓓(Q, ℝ)) : ∃ v : C(Y, ℝ),
      Tendsto (fun η : Ioi (0 : ℝ) => killedIteratedResolventRep hd hg j 0
        (pow_pos zero_lt_three M.val) η a
        (selectionCubeLoad 0 r (restrictCubeContinuous 0 r ⟨⇑g, g.continuous⟩)) []) F (𝓝 v) := by
    obtain ⟨v, ⟨_, load, hl, ht, _⟩, _⟩ := h ⟨⇑g, g.continuous⟩
    have he : load = selectionCubeLoad 0 r (restrictCubeContinuous 0 r ⟨⇑g, g.continuous⟩) :=
      Subtype.ext (Lp.ext (hl.trans (selectionCubeLoad_ae _ _ _).symm))
    subst load
    exact ⟨_, ht⟩
  obtain ⟨_, load, hl, ht, _⟩ := hu
  let ev : C(Y, ℝ) → ℝ := fun v => v ⟨x, subset_closure hx⟩
  have he : Continuous ev := continuous_eval_const _
  have ht' := (he.tendsto (u.restrict Y)).comp (ht.comp hν)
  refine tendsto_nhds_unique (ht'.congr (fun n => ?_)) (identify hd hg j M a hv ho hL hs x f hz hν)
  obtain ⟨v, hv', he⟩ := viscous_values hd hg j M a (ν n)
    ((hv.2 d hd γ hg (ν n)).2 j).1 f hz load hl
  exact (DFunLike.congr_fun he ⟨x, subset_closure hx⟩).trans (hv' x)

end

open Interfaces.Occupation Interfaces.Event

/-- Proposition 2.9(i). Identification of the killed potential on the closed-cube event. -/
theorem occupationModulusI (hv : viscousLawsStmt) (ho : occupationMartingaleStmt) :
    occupationModulusIStmt := by
  intro d inst hd γ hg P Acc A hA L hL hcc hsub j x M hx a ha f hz
  let J : OmegaReg d γ := ⟨j.1, hA j.2⟩
  let m : ℤ := M.val
  have hm : (3 : ℝ) ^ m = (3 : ℝ) ^ M.val := zpow_natCast _ _
  have hex (g : C(Vec d, ℝ)) : ∃! u, isZeroKilledResolvent hd hg J 0
      (pow_pos zero_lt_three M.val) ⟨a, ha⟩
      (restrictCubeContinuous 0 ((3 : ℝ) ^ M.val) g) u := by
    have h := SelectionGrid.zeroKilledResolventExistsUnique hd hg P Acc hcc J (hsub j.2)
      m 0 (fun i => ⟨0, by simp⟩) ⟨a, ha⟩
    have aux (R : ℝ) (he : (3 : ℝ) ^ m = R) (hr : 0 < R) :
        ∃! u, isZeroKilledResolvent hd hg J 0 hr ⟨a, ha⟩ (restrictCubeContinuous 0 R g) u := by
      subst R
      exact h (g.restrict _)
    exact aux _ hm _
  obtain ⟨u, hu, huniq⟩ := hex f
  exact ⟨u, ⟨hu, pointwise_limit hd hg J M ⟨a, ha⟩ hv ho (hL j) hex x hx f hz u hu⟩,
    fun v hv' => huniq v hv'.1⟩

end SpontaneousStochasticity.Deductions.Occupation
