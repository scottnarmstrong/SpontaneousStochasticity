module

public import SpontaneousStochasticity.Goodexit.EndpointExtension
import SpontaneousStochasticity.Goodexit.CrossingArc
public import Algsuperdiff.Section5.Trace.HitExitBridge

/-!
# Lattice trace of the shortened crossing arc

Use units in which a cell has side one. Uniformly sample the arc between the
two intermediate radii and add at most four lattice steps at either end.
-/

public section

namespace SpontaneousStochasticity.Goodexit

open Homogenization MarkovProcess Set
open Algsuperdiff.Section5.Percolation Algsuperdiff.Section5.Trace
open scoped ENNReal NNReal

variable {d : ℕ}

private theorem trace_rounding_error (x : Vec d) (i : Fin d) :
    |x i - ((nearestTriadicSite 0 x i : ℤ) : ℝ)| ≤ 1 / 2 := by
  simpa only [nearestTriadicSite, zpow_zero, div_one] using abs_sub_round (x i)

private theorem trace_inner_endpoint (k : ℕ) {x : Vec d}
    (hx : ‖x‖ = (3 : ℝ) ^ k / 2 + 3) :
    ∃ a : Site d, inCube k a ∧ siteDist a (nearestTriadicSite 0 x) ≤ 4 := by
  apply exit_lattice_inner_endpoint
  intro i
  have hnorm := norm_le_pi_norm x i
  rw [Real.norm_eq_abs, hx] at hnorm
  have he : |((nearestTriadicSite 0 x i : ℤ) : ℝ)| ≤ (3 : ℝ) ^ k / 2 + 7 / 2 := by
    have hh := abs_sub_abs_le_abs_sub ((nearestTriadicSite 0 x i : ℤ) : ℝ) (x i)
    rw [abs_sub_comm] at hh
    linarith only [hnorm, hh, trace_rounding_error x i]
  rw [← Int.cast_abs, ← Int.natCast_natAbs] at he
  rw [Int.cast_natCast] at he
  have he' : (2 : ℝ) * ((nearestTriadicSite 0 x i).natAbs : ℝ) ≤ (3 : ℝ) ^ k + 7 := by
    linarith only [he]
  exact_mod_cast he'

private theorem trace_outer_endpoint (k : ℕ) {x : Vec d}
    (hK : (16 : ℝ) ≤ (3 : ℝ) ^ k)
    (hx : ‖x‖ = (3 : ℝ) ^ (k + 1) / 2 - 3) :
    ∃ b : Site d, ¬inCube (k + 1) b ∧ siteDist (nearestTriadicSite 0 x) b ≤ 4 := by
  apply exit_lattice_outer_endpoint
  let R := (3 : ℝ) ^ (k + 1) / 2 - 3
  have hR : 0 < R := by
    dsimp only [R]
    rw [pow_succ]
    linarith only [hK]
  have hi : ∃ i : Fin d, R ≤ |x i| := by
    by_contra! h
    have hlt : dist x (0 : Vec d) < R := (dist_pi_lt_iff hR).2 (fun i => by
      simpa only [Real.dist_eq, Pi.zero_apply, sub_zero] using h i)
    rw [dist_zero_right, hx] at hlt
    exact (lt_irrefl R) hlt
  obtain ⟨i, hi⟩ := hi
  refine ⟨i, ?_⟩
  have hh := abs_sub_abs_le_abs_sub (x i) ((nearestTriadicSite 0 x i : ℤ) : ℝ)
  have hb : (3 : ℝ) ^ (k + 1) ≤ 2 * |((nearestTriadicSite 0 x i : ℤ) : ℝ)| + 7 := by
    dsimp only [R] at hi
    linarith only [hh, hi, trace_rounding_error x i]
  rw [← Int.cast_abs, ← Int.natCast_natAbs] at hb
  exact_mod_cast hb

private theorem trace_closedCell_visit (x : Vec d) :
    x ∈ closedPartitionCube 0 (nearestTriadicSite 0 x) :=
  cubeSet_partitionCube_subset_closedPartitionCube _ _
    (mem_partitionCube_nearestTriadicSite 0 x)

private theorem trace_eligible_of_visit {k : ℕ} {x : Vec d} {z : Site d}
    (hx : x ∈ closedPartitionCube 0 z)
    (hl : (3 : ℝ) ^ k / 2 + 3 ≤ ‖x‖)
    (hu : ‖x‖ ≤ (3 : ℝ) ^ (k + 1) / 2 - 3) :
    closure (openEnlargedPartitionCube 0 z) ⊆
      Metric.ball (0 : Vec d) ((3 : ℝ) ^ (k + 1) / 2) \
        Metric.closedBall (0 : Vec d) ((3 : ℝ) ^ k / 2) := by
  intro y hy
  rw [openEnlargedPartitionCube, zpow_zero, mul_one, closure_ball _ (by norm_num)] at hy
  have hx' := Metric.mem_closedBall.1 hx
  have hy' := Metric.mem_closedBall.1 hy
  simp only [zpow_zero, mul_one] at hx'
  have hdist : dist x y ≤ 2 := by
    have ht := dist_triangle_right x y (rescaleSite 0 z)
    linarith only [ht, hx', hy']
  have hn := abs_le.mp ((abs_norm_sub_norm_le x y).trans (by simpa only [dist_eq_norm] using hdist))
  constructor
  · rw [Metric.mem_ball, dist_zero_right]
    linarith only [hn.1, hu]
  · rw [Metric.mem_closedBall, dist_zero_right]
    exact not_le.mpr (by linarith only [hn.2, hl])

private theorem trace_count_after_extension {Γ Δ : List (Site d)} {E : Finset (Site d)}
    (Good : Site d → Prop) [DecidablePred Good]
    (he : Δ.toFinset = Γ.toFinset ∪ E) :
    (Δ.toFinset.filter Good).card ≤ (Γ.toFinset.filter Good).card + E.card := by
  rw [he, Finset.filter_union]
  exact (Finset.card_union_le _ _).trans
    (Nat.add_le_add_left (Finset.card_filter_le _ _) _)

/-- The shortened continuous arc visits at least one quarter of the
triadic ratio in good cells, and the closures of their outer cubes lie
strictly between the two cubical boundaries. -/
theorem exit_arc_trace (k : ℕ) (hK : (16 : ℝ) ≤ (3 : ℝ) ^ k)
    (Good : Site d → Prop) [DecidablePred Good]
    (hcross : ∀ Δ : List (Site d), IsPathFrom k Δ →
      (3 / 4 : ℝ) * 3 ^ k ≤ (Δ.toFinset.filter Good).card)
    (w : ContinuousPath (Vec d)) (T : NNReal)
    (hstart : ‖w 0‖ = (3 : ℝ) ^ k / 2 + 3)
    (hend : ‖w T‖ = (3 : ℝ) ^ (k + 1) / 2 - 3)
    (harc : ∀ t : NNReal, t ≤ T → (3 : ℝ) ^ k / 2 + 3 ≤ ‖w t‖ ∧
      ‖w t‖ ≤ (3 : ℝ) ^ (k + 1) / 2 - 3) :
    ∃ G : Finset (Site d), (1 / 4 : ℝ) * 3 ^ k ≤ G.card ∧
      ∀ z ∈ G, Good z ∧ (∃ t : NNReal, t ≤ T ∧ w t ∈ closedPartitionCube 0 z) ∧
        closure (openEnlargedPartitionCube 0 z) ⊆
          Metric.ball (0 : Vec d) ((3 : ℝ) ^ (k + 1) / 2) \
            Metric.closedBall (0 : Vec d) ((3 : ℝ) ^ k / 2) := by
  have htop : ContinuousPath.exitTime univ w = ⊤ := by
    rw [ContinuousPath.exitTime]
    simp
  obtain ⟨M, hM, _, htrace, hcubes⟩ := exists_uniformCubeTrace_lt_exitTime univ w T
    (by rw [htop]; exact ENNReal.coe_lt_top) 0
  let Γ := uniformCubeTrace 0 M w T
  have hhead : Γ.head? = some (nearestTriadicSite 0 (w 0)) := by
    simp [Γ, uniformCubeTrace, cubeTrace, List.ofFn_succ, uniformSampleTime]
  have hlast : Γ.getLast? = some (nearestTriadicSite 0 (w T)) := by
    have hMR : (M : NNReal) ≠ 0 := by exact_mod_cast hM.ne'
    have hlast : uniformSampleTime T M (Fin.last M) = T := by
      unfold uniformSampleTime
      rw [Fin.val_last, mul_div_cancel_left₀ T hMR]
    dsimp only [Γ, uniformCubeTrace, cubeTrace]
    rw [List.ofFn_succ_last]
    simp only [List.getLast?_append, List.getLast?_singleton, Option.some_or, hlast]
  obtain ⟨a, ha, had⟩ := trace_inner_endpoint k hstart
  obtain ⟨b, hb, hbd⟩ := trace_outer_endpoint k hK hend
  obtain ⟨Δ, hΔ, E, hE, hsites⟩ := exit_lattice_extend_four htrace hhead hlast had hbd ha hb
  have hcount := trace_count_after_extension Good hsites
  have hcountR : ((Δ.toFinset.filter Good).card : ℝ) ≤
      ((Γ.toFinset.filter Good).card : ℝ) + 8 := by exact_mod_cast hcount.trans (Nat.add_le_add_left hE _)
  refine ⟨Γ.toFinset.filter Good, by linarith only [hcross Δ hΔ, hcountR, hK], ?_⟩
  intro z hz
  obtain ⟨hzΓ, hzGood⟩ := Finset.mem_filter.1 hz
  have hzΓ' : z ∈ List.ofFn (fun j : Fin (M + 1) => nearestTriadicSite 0
      (w (uniformSampleTime T M j))) := List.mem_toFinset.1 hzΓ
  obtain ⟨j, hj⟩ := List.mem_ofFn.1 hzΓ'
  let t := uniformSampleTime T M j
  have ht : t ≤ T := by
    dsimp only [t, uniformSampleTime]
    rw [div_le_iff₀ (by exact_mod_cast hM : (0 : NNReal) < M)]
    exact (mul_le_mul_left (by exact_mod_cast Nat.lt_succ_iff.mp j.2 : (j.1 : NNReal) ≤ M) _).trans_eq
      (mul_comm _ _)
  have hzcell : w t ∈ closedPartitionCube 0 z := hj ▸ trace_closedCell_visit (w t)
  exact ⟨hzGood, ⟨t, ht, hzcell⟩, trace_eligible_of_visit hzcell (harc t ht).1 (harc t ht).2⟩

/-- Before a finite exit from the normalized outer cube, every continuous
path started in the inner cube has the required number of eligible visits. -/
theorem exit_preExit_arc_trace (k : ℕ) (hK : (16 : ℝ) ≤ (3 : ℝ) ^ k)
    (Good : Site d → Prop) [DecidablePred Good]
    (hcross : ∀ Δ : List (Site d), IsPathFrom k Δ →
      (3 / 4 : ℝ) * 3 ^ k ≤ (Δ.toFinset.filter Good).card)
    (w : ContinuousPath (Vec d))
    (hstart : ‖w 0‖ ≤ (3 : ℝ) ^ k / 2)
    (hfin : ContinuousPath.exitTime (Metric.ball 0 ((3 : ℝ) ^ (k + 1) / 2)) w < ⊤) :
    ∃ G : Finset (Site d), (1 / 4 : ℝ) * 3 ^ k ≤ G.card ∧
      ∀ z ∈ G, Good z ∧
        (∃ t : NNReal, (t : ℝ≥0∞) <
          ContinuousPath.exitTime (Metric.ball 0 ((3 : ℝ) ^ (k + 1) / 2)) w ∧
          w t ∈ closedPartitionCube 0 z) ∧
        closure (openEnlargedPartitionCube 0 z) ⊆
          Metric.ball (0 : Vec d) ((3 : ℝ) ^ (k + 1) / 2) \
            Metric.closedBall (0 : Vec d) ((3 : ℝ) ^ k / 2) := by
  let R : ℝ := (3 : ℝ) ^ (k + 1) / 2
  let r : ℝ := (3 : ℝ) ^ k / 2
  change ‖w 0‖ ≤ r at hstart
  let U := Metric.ball (0 : Vec d) R
  let T := (ContinuousPath.exitTime U w).toNNReal
  have hTR : (T : ℝ≥0∞) = ContinuousPath.exitTime U w := ENNReal.coe_toNNReal hfin.ne
  have hRr : R = 3 * r := by dsimp only [R, r]; rw [pow_succ]; ring
  have hr : 8 ≤ r := by dsimp only [r]; linarith only [hK]
  have h0 : w 0 ∈ U := by
    rw [Metric.mem_ball, dist_zero_right, hRr]
    linarith only [hstart, hr]
  have hfront := ContinuousPath.coordinate_exitTime_mem_frontier U Metric.isOpen_ball w h0 hfin.ne
  change w T ∈ frontier (Metric.ball 0 R) at hfront
  rw [frontier_ball _ (by rw [hRr]; positivity), Metric.mem_sphere, dist_zero_right] at hfront
  let f (s : ℝ) := ‖w s.toNNReal‖
  have hf : Continuous f := (w.continuous.comp continuous_real_toNNReal).norm
  have hfa : f 0 ≤ r + 3 := by
    dsimp only [f]
    rw [Real.toNNReal_zero]
    linarith only [hstart]
  have hfb : R - 3 ≤ f (T : ℝ) := by
    dsimp only [f]
    rw [Real.toNNReal_coe, hfront]
    linarith
  obtain ⟨a, b, ha, hab, hbT, hva, hvb, hband⟩ :=
    exit_exists_crossing_arc hf T.coe_nonneg hfa (by rw [hRr]; linarith only [hr]) hfb
  have hb : 0 ≤ b := ha.trans hab
  have hbT' : b < (T : ℝ) := by
    refine lt_of_le_of_ne hbT ?_
    intro he
    rw [he, show f (T : ℝ) = R by simp only [f, Real.toNNReal_coe, hfront]] at hvb
    linarith only [hvb]
  let a' := a.toNNReal
  let b' := b.toNNReal
  have hact : a' ≤ b' := Real.toNNReal_le_toNNReal hab
  have hact' : b' < T := by
    rw [← NNReal.coe_lt_coe, Real.coe_toNNReal b hb]
    exact hbT'
  let v := ContinuousPath.shift a' w
  have hvs : ‖v 0‖ = r + 3 := by
    change ‖w (a' + 0)‖ = _
    rw [add_zero]
    exact hva
  have hve : ‖v (b' - a')‖ = R - 3 := by
    change ‖w (a' + (b' - a'))‖ = _
    rw [add_tsub_cancel_of_le hact]
    exact hvb
  have hvarc (t : NNReal) (ht : t ≤ b' - a') : r + 3 ≤ ‖v t‖ ∧ ‖v t‖ ≤ R - 3 := by
    have ht' : a' + t ≤ b' := (add_le_add_right ht a').trans_eq (add_tsub_cancel_of_le hact)
    have hmem : ((a' + t : NNReal) : ℝ) ∈ Icc a b := by
      constructor
      · rw [NNReal.coe_add, Real.coe_toNNReal a ha]
        exact le_add_of_nonneg_right t.coe_nonneg
      · rw [← Real.coe_toNNReal b hb]
        exact_mod_cast ht'
    change r + 3 ≤ ‖w (a' + t)‖ ∧ ‖w (a' + t)‖ ≤ R - 3
    simpa only [f, Real.toNNReal_coe, mem_Icc] using hband _ hmem
  obtain ⟨G, hG, hvis⟩ := exit_arc_trace k hK Good hcross v (b' - a') hvs hve hvarc
  refine ⟨G, hG, fun z hz => ?_⟩
  obtain ⟨hzGood, ⟨t, ht, hcell⟩, hsite⟩ := hvis z hz
  have ht' : a' + t ≤ b' := (add_le_add_right ht a').trans_eq (add_tsub_cancel_of_le hact)
  refine ⟨hzGood, ⟨a' + t, ?_, hcell⟩, hsite⟩
  rw [← hTR, ENNReal.coe_lt_coe]
  exact ht'.trans_lt hact'

end SpontaneousStochasticity.Goodexit
