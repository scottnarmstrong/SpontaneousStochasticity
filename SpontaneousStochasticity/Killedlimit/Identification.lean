module

public import SpontaneousStochasticity.Interfaces.Lpselect
import SpontaneousStochasticity.Killedlimit.Boundary
import SpontaneousStochasticity.Classical.CubeGeometry
import SpontaneousStochasticity.KBridge.Occupation
import Mathlib.Topology.UniformSpace.CompactConvergence
import Mathlib.Topology.UniformSpace.HeineCantor

/-! # The discounted occupation formula for the limiting killed resolvent -/

public section

namespace SpontaneousStochasticity.Killedlimit

open Filter Homogenization MarkovProcess MeasureTheory Resolvent Set Viscous
open Interfaces.Gridselect Interfaces.Lpselect
open scoped BoundedContinuousFunction ENNReal Topology ZeroAtInfty

noncomputable section

variable {d : ℕ}

private theorem continuous_extendCubeDatum_c0 {Q : Set (Vec d)} (hQ : IsOpen Q)
    (f : C₀(Q, ℝ)) : Continuous (extendCubeDatum Q f.toBCF) := by
  refine continuous_iff_continuousAt.mpr fun x => ?_
  by_cases hx : x ∈ Q
  · apply ContinuousOn.continuousAt _ (hQ.mem_nhds hx)
    apply continuousOn_iff_continuous_domRestrict.mpr
    refine f.continuous.congr fun y => ?_
    change f y = extendCubeDatum Q f.toBCF y
    rw [extendCubeDatum_apply, dite_eq_left y.property]
    rfl
  · rw [Metric.continuousAt_iff, extendCubeDatum_apply, dite_eq_right hx]
    intro ε hε
    have hc : {y : Q | dist (f y) 0 < ε} ∈ cocompact Q :=
      (zero_at_infty f) (Metric.ball_mem_nhds 0 hε)
    obtain ⟨S, hS, hSc⟩ := mem_cocompact.mp hc
    have hxS : x ∈ (Subtype.val '' S)ᶜ := fun ⟨y, _, hy⟩ => hx (hy ▸ y.property)
    obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp
      ((hS.image continuous_subtype_val).isClosed.isOpen_compl.mem_nhds hxS)
    refine ⟨δ, hδ, fun y hy => ?_⟩
    rw [extendCubeDatum_apply]
    split_ifs with hyQ
    · exact hSc (fun h => hball hy ⟨⟨y, hyQ⟩, h, rfl⟩)
    · simpa only [dist_self] using hε

private theorem left_good_neBot {G : Set ℝ} (hG : ∀ᵐ r ∂volume.restrict (Ioi 0), r ∈ G)
    {R : ℝ} (hR : 0 < R) : (𝓝[Iio R ∩ G] R).NeBot := by
  apply nhdsWithin_neBot.mpr
  intro t ht
  obtain ⟨a, b, hab, hs⟩ := mem_nhds_iff_exists_Ioo_subset.mp ht
  let J := Ioo (max a 0) R
  have hJ : J ⊆ Ioi (0 : ℝ) := fun r hr => (le_max_right a 0).trans_lt hr.1
  have hμ : volume.restrict J ≠ 0 := by
    rw [Ne, Measure.restrict_eq_zero, Real.volume_Ioo]
    exact (ENNReal.ofReal_pos.mpr (sub_pos.mpr (max_lt hab.1 hR))).ne'
  let : NeBot (ae (volume.restrict J)) := ae_neBot.mpr hμ
  have hgood := hG.filter_mono (ae_mono (Measure.restrict_mono hJ le_rfl))
  obtain ⟨r, hr, hg⟩ := ((ae_restrict_mem (μ := volume) measurableSet_Ioo).and hgood).exists
  exact ⟨r, hs ⟨(le_max_left a 0).trans_lt hr.1, hr.2.trans hab.2⟩, hr.2, hg⟩

private theorem eventually_small_frontier {R : ℝ} (hR : 0 < R) (v : C(Vec d, ℝ))
    (hv : ∀ y ∉ openCube 0 R, v y = 0) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ r : ℝ in 𝓝[<] R, ∀ y ∈ frontier (openCube (0 : Vec d) r), ‖v y‖ < ε := by
  let Q := openCube (0 : Vec d) R
  have hcompact : IsCompact (closure Q) := by
    rw [SpontaneousStochasticity.Classical.closure_openCube_eq_supClosedBall 0 hR]
    exact isCompact_closedBall _ _
  obtain ⟨δ, hδ, hmod⟩ := Metric.uniformContinuousOn_iff.mp
    (hcompact.uniformContinuousOn_of_continuous v.continuous.continuousOn) ε hε
  have hlower : ∀ᶠ r : ℝ in 𝓝[<] R, max 0 (R - 2 * δ) < r :=
    mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds (max_lt hR (by linarith only [hδ])))
  filter_upwards [hlower, self_mem_nhdsWithin (s := Iio R)] with r hr hlt y hy
  have hr₀ := (le_max_left 0 (R - 2 * δ)).trans_lt hr
  have hlt : r < R := hlt
  have hnorm : ‖y‖ = r / 2 := by
    rw [frontier, SpontaneousStochasticity.Classical.closure_openCube_eq_supClosedBall 0 hr₀,
      SpontaneousStochasticity.Classical.openCube_eq_supBall 0 hr₀, Metric.isOpen_ball.interior_eq,
      Set.mem_sdiff, Metric.mem_closedBall, Metric.mem_ball, dist_zero_right, not_lt] at hy
    exact le_antisymm hy.1 hy.2
  let y' : Vec d := (R / r) • y
  have hy' : ‖y'‖ = R / 2 := by
    rw [norm_smul, hnorm, Real.norm_eq_abs, abs_of_nonneg (div_nonneg hR.le hr₀.le)]
    field_simp
  have hyQ : y ∈ closure Q := by
    rw [SpontaneousStochasticity.Classical.closure_openCube_eq_supClosedBall 0 hR,
      Metric.mem_closedBall, dist_zero_right, hnorm]
    linarith only [hlt]
  have hy'Q : y' ∈ closure Q := by
    rw [SpontaneousStochasticity.Classical.closure_openCube_eq_supClosedBall 0 hR,
      Metric.mem_closedBall, dist_zero_right, hy']
  have hv' : v y' = 0 := hv y' (by
    rw [SpontaneousStochasticity.Classical.openCube_eq_supBall 0 hR,
      Metric.mem_ball, dist_zero_right, hy']
    exact lt_irrefl _)
  have hdist : dist y' y < δ := by
    rw [dist_eq_norm, show y' - y = (R / r - 1) • y by rw [sub_smul, one_smul],
      norm_smul, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr ((le_div_iff₀ hr₀).mpr (by simpa using hlt.le))),
      hnorm]
    have hdiff : (R / r - 1) * (r / 2) = (R - r) / 2 := by field_simp
    rw [hdiff]
    linarith only [(le_max_right 0 (R - 2 * δ)).trans_lt hr]
  simpa only [hv', dist_zero_left] using hmod y' hy'Q y hyQ hdist

private theorem integrate_inner_limit {R : ℝ} (μ : PathLaw d) (F : Vec d →ᵇ ℝ)
    {lam : ℝ} (hlam : 0 < lam) :
    Tendsto (fun r : ℝ => ∫ w, occupationIntegral (openCube 0 r) lam F w ∂μ.toMeasure)
      (𝓝[<] R) (𝓝 (∫ w, occupationIntegral (openCube 0 R) lam F w ∂μ.toMeasure)) := by
  apply tendsto_integral_filter_of_dominated_convergence (fun _ => ‖F‖ / lam)
  · exact Eventually.of_forall fun r =>
      (killedlimit_measurable_occupation _ (isOpen_set_pi finite_univ
        (fun _ _ => isOpen_Ioo)) lam F).aestronglyMeasurable
  · exact Eventually.of_forall fun r => Eventually.of_forall
      (killedlimit_norm_occupation_le (openCube 0 r) hlam F)
  · exact integrable_const _
  · exact Eventually.of_forall fun w => killedlimit_occupation_tendsto tendsto_const_nhds
      (Exitcont.continuousWithinAt_cube_exitTime_left 0 w R).tendsto hlam F

/-- A zero-boundary limit representing the closed-cube resolvent is the expected
discounted occupation under the fixed-start weak limit of the viscous laws. -/
theorem killedlimit_occupation_of_selected {gamma : ℝ} (hd : 2 ≤ d)
    (hg : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32) (j : OmegaReg d gamma)
    (L : Vec d → PathLaw d) (hL : isSelectedPathLaw hd hg j L)
    {R : ℝ} (hR : 0 < R) (lam : Ioi (0 : ℝ)) (f : C₀(openCube (0 : Vec d) R, ℝ))
    (v : C(Vec d, ℝ)) (hv : isZeroKilledResolvent hd hg j 0 hR lam f.toBCF v) :
    ContinuousOn v (closure (openCube (0 : Vec d) R)) ∧
      (∀ y ∈ frontier (openCube (0 : Vec d) R), v y = 0) ∧
      ∀ x ∈ openCube (0 : Vec d) R,
        v x = ∫ w, cubeOccupation (openCube (0 : Vec d) R) lam.1 f.toBCF w ∂(L x).toMeasure := by
  let : NeZero d := ⟨Nat.ne_of_gt (lt_of_lt_of_le Nat.zero_lt_two hd)⟩
  let Q := openCube (0 : Vec d) R
  have hQ : IsOpen Q := isOpen_set_pi finite_univ (fun _ _ => isOpen_Ioo)
  obtain ⟨hv₀, load, hload, hlim, _⟩ := hv
  refine ⟨v.continuous.continuousOn, fun y hy => hv₀ y (by
    rw [frontier, hQ.interior_eq] at hy
    exact hy.2), ?_⟩
  intro x hx
  let νfilter := comap (Subtype.val : Ioi (0 : ℝ) → ℝ) (𝓝[>] (0 : ℝ))
  have hνmem : range (Subtype.val : Ioi (0 : ℝ) → ℝ) ∈ 𝓝[>] (0 : ℝ) := by
    rw [Subtype.range_coe]
    exact self_mem_nhdsWithin
  let : νfilter.NeBot := (inferInstance : (𝓝[>] (0 : ℝ)).NeBot).comap_of_range_mem hνmem
  let V (ν : Ioi (0 : ℝ)) := killedIteratedResolventRep hd hg j 0 hR ν lam load []
  let u : C(closure Q, ℝ) := v.restrict (closure Q)
  change Tendsto V νfilter (𝓝 u) at hlim
  let F : Vec d →ᵇ ℝ := BoundedContinuousFunction.mkOfBound
    ⟨extendCubeDatum Q f.toBCF, continuous_extendCubeDatum_c0 hQ f⟩ (2 * ‖f.toBCF‖)
    (fun a b => by
      change dist (extendCubeDatum Q f.toBCF a) (extendCubeDatum Q f.toBCF b) ≤ 2 * ‖f.toBCF‖
      calc
        _ ≤ dist (extendCubeDatum Q f.toBCF a) 0 + dist 0 (extendCubeDatum Q f.toBCF b) :=
          dist_triangle _ _ _
        _ ≤ 2 * ‖f.toBCF‖ := by
          rw [dist_zero_right, dist_zero_left, two_mul]
          exact add_le_add (abs_extendCubeDatum_le_norm 0 R f.toBCF a)
            (abs_extendCubeDatum_le_norm 0 R f.toBCF b))
  let Lν (ν : Ioi (0 : ℝ)) := livePathLawFor hd hg j ν
  have hvocc (ν : Ioi (0 : ℝ)) {y : Vec d} (hy : y ∈ Q) :
      V ν ⟨y, subset_closure hy⟩ = ∫ w, occupationIntegral Q lam.1 F w ∂(Lν ν y).toMeasure :=
    KBridge.killedResolventRep_eq_occupation hd hg j ν
      (livePathLawFor_isViscousPathFamily hd hg j ν) 0 hR lam.2.le f.toBCF load.1 hload load.2 hy
  let G (r : ℝ) := ∫ w, occupationIntegral (openCube 0 r) lam.1 F w ∂(L x).toMeasure
  let Gν (ν : Ioi (0 : ℝ)) (r : ℝ) :=
    ∫ w, occupationIntegral (openCube 0 r) lam.1 F w ∂(Lν ν x).toMeasure
  let good := {r : ℝ | Tendsto (fun ν => Gν ν r) νfilter (𝓝 (G r))}
  have hgood : ∀ᵐ r ∂volume.restrict (Ioi 0), r ∈ good :=
    killedlimit_good_sides (hL x) 0 lam.2 F
  let rfilter := 𝓝[Iio R ∩ good] R
  let : rfilter.NeBot := left_good_neBot hgood hR
  have hleft : rfilter ≤ 𝓝[<] R := nhdsWithin_mono _ inter_subset_left
  have hsmall : ∀ᶠ r in rfilter, r ∈ Iio R ∩ good := self_mem_nhdsWithin
  have hxnorm : ‖x‖ < R / 2 := by
    simpa only [Q, SpontaneousStochasticity.Classical.openCube_eq_supBall 0 hR,
      Metric.mem_ball, dist_zero_right] using hx
  have hstart : ∀ᶠ r : ℝ in rfilter, max 0 (2 * ‖x‖) < r :=
    (hleft.trans nhdsWithin_le_nhds) (Ioi_mem_nhds (max_lt hR (by linarith only [hxnorm])))
  have hG : Tendsto G rfilter (𝓝 (G R)) :=
    (integrate_inner_limit (L x) F lam.2).mono_left hleft
  have hcompact : IsCompact (closure Q) := by
    rw [SpontaneousStochasticity.Classical.closure_openCube_eq_supClosedBall 0 hR]
    exact isCompact_closedBall _ _
  let : CompactSpace (closure Q) := isCompact_iff_compactSpace.mp hcompact
  have hUniform : ∀ ε > 0, ∀ᶠ ν in νfilter, ∀ y : closure Q, ‖V ν y - v y‖ < ε := by
    intro ε hε
    have h := Metric.tendstoUniformly_iff.mp (ContinuousMap.tendsto_iff_tendstoUniformly.mp hlim) ε hε
    exact h.mono fun ν hν y => by
      rw [← dist_eq_norm, dist_comm]
      exact hν y
  have hAt : Tendsto (fun ν => V ν ⟨x, subset_closure hx⟩) νfilter (𝓝 (v x)) :=
    (continuous_eval_const (⟨x, subset_closure hx⟩ : closure Q)).continuousAt.tendsto.comp hlim
  change v x = G R
  apply sub_eq_zero.mp
  apply norm_eq_zero.mp
  refine le_antisymm (le_of_forall_pos_le_add fun ε hε => ?_) (norm_nonneg _)
  rw [zero_add]
  apply le_of_tendsto (tendsto_const_nhds.sub hG).norm
  filter_upwards [hsmall, hstart, (eventually_small_frontier hR v hv₀ (half_pos hε)).filter_mono hleft]
    with r hr hxr hbd
  have hr₀ := (le_max_left 0 (2 * ‖x‖)).trans_lt hxr
  have hrR : r < R := hr.1
  have hxU : x ∈ openCube 0 r := by
    rw [SpontaneousStochasticity.Classical.openCube_eq_supBall 0 hr₀, Metric.mem_ball, dist_zero_right]
    linarith only [(le_max_right 0 (2 * ‖x‖)).trans_lt hxr]
  have hsub : closure (openCube (0 : Vec d) r) ⊆ Q := by
    change closure (openCube (0 : Vec d) r) ⊆ openCube 0 R
    rw [SpontaneousStochasticity.Classical.closure_openCube_eq_supClosedBall 0 hr₀,
      SpontaneousStochasticity.Classical.openCube_eq_supBall 0 hR]
    exact Metric.closedBall_subset_ball (by linarith only [hrR])
  have hgν : Tendsto (fun ν => Gν ν r) νfilter (𝓝 (G r)) := hr.2
  apply le_of_tendsto (hAt.sub hgν).norm
  filter_upwards [hUniform (ε / 2) (half_pos hε)] with ν hν
  rw [hvocc ν hx]
  apply (killedlimit_boundary_error (livePathLawFor_isViscousPathFamily hd hg j ν) 0
    hr₀ hrR hxU lam.2 F).2.2 ε
  intro y hy
  have hyQ := hsub (frontier_subset_closure hy)
  change ‖∫ w, occupationIntegral Q lam.1 F w ∂(Lν ν y).toMeasure‖ ≤ ε
  rw [← hvocc ν hyQ]
  have hsum := norm_add_le (V ν ⟨y, subset_closure hyQ⟩ - v y) (v y)
  rw [sub_add_cancel] at hsum
  exact hsum.trans (by linarith only [hν ⟨y, subset_closure hyQ⟩, hbd y hy])

end

end SpontaneousStochasticity.Killedlimit
