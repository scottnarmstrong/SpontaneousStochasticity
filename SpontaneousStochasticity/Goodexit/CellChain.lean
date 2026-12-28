module

public import SpontaneousStochasticity.Goodexit.ArcTrace
public import SpontaneousStochasticity.Goodexit.RestartCount
public import SpontaneousStochasticity.Goodexit.Restart
import Algsuperdiff.Section5.Provider.OnePointChainPath
import Algsuperdiff.Section5.Trace.GoodCubeCrossing
import Mathlib.Algebra.Order.Floor.Semiring

/-!
# Chaining over eligible good cells

The carrier map places the normalized lattice cells in the physical
cube. The number of completed exit cycles is the ceiling in Step 3.
-/

public section

namespace SpontaneousStochasticity.Goodexit

open Homogenization MarkovProcess Set MeasureTheory
open Algsuperdiff.Section5.Percolation Algsuperdiff.Section5.Trace Algsuperdiff.Section5.Provider
open Algsuperdiff.Process.ContinuousPath
open scoped ENNReal NNReal

variable {d : ℕ}

private theorem normalized_exitTime_eq (e : Vec d ≃ₜ Vec d) (U : Set (Vec d))
    (w : ContinuousPath (Vec d)) :
    ContinuousPath.exitTime U ((⟨e.symm, e.symm.continuous⟩ : C(Vec d, Vec d)).comp w) =
      ContinuousPath.exitTime (e '' U) w := by
  unfold ContinuousPath.exitTime
  congr 1
  ext s
  change (∃ t : NNReal, s = (t : ℝ≥0∞) ∧ e.symm (w t) ∉ U) ↔ _
  have he (x : Vec d) : e.symm x ∈ U ↔ x ∈ e '' U := by
    constructor
    · intro hx
      exact ⟨e.symm x, hx, e.apply_symm_apply x⟩
    · rintro ⟨y, hy, rfl⟩
      rwa [e.symm_apply_apply]
  simp only [mem_ofPred_eq, he]

private theorem eligible_site_inCube {k : ℕ} {z : Site d}
    (h : closure (openEnlargedPartitionCube 0 z) ⊆
      Metric.ball (0 : Vec d) ((3 : ℝ) ^ k / 2)) : inCube k z := by
  have hc : rescaleSite 0 z ∈ Metric.ball (0 : Vec d) ((3 : ℝ) ^ k / 2) :=
    h (subset_closure (Metric.mem_ball_self (by change 0 < (3 / 2 : ℝ) * (3 : ℝ) ^ (0 : ℤ); positivity)))
  intro i
  have hi := (dist_pi_lt_iff (by positivity : 0 < (3 : ℝ) ^ k / 2)).1 (Metric.mem_ball.1 hc) i
  simp only [Real.dist_eq, Pi.zero_apply, sub_zero, rescaleSite, zpow_zero, mul_one,
    ← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast] at hi
  have hz : (2 : ℝ) * ((z i).natAbs : ℝ) < (3 : ℝ) ^ k := by linarith only [hi]
  exact_mod_cast hz

private theorem exit_trace_visitFinset (e : Vec d ≃ₜ Vec d) {r : ℕ}
    (sites : Fin r ↪ Site d) (U : Set (Vec d)) (w : ContinuousPath (Vec d))
    (G : Finset (Site d))
    (henum : ∀ z ∈ G, ∃ i : Fin r, sites i = z)
    (hvisit : ∀ z ∈ G, ∃ t : NNReal, (t : ℝ≥0∞) < ContinuousPath.exitTime (e '' U) w ∧
      e.symm (w t) ∈ closedPartitionCube 0 z) :
    ∃ B : Finset ℕ, G.card = B.card ∧ ∀ i ∈ B,
      ∃ t : NNReal, (t : ℝ≥0∞) < ContinuousPath.exitTime (e '' U) w ∧
        w t ∈ e '' enumeratedClosedCubeFamily 0 sites i := by
  classical
  let I := Finset.univ.filter fun i : Fin r => sites i ∈ G
  let B := I.image Fin.val
  have hI : I.image sites = G := by
    ext z
    constructor
    · rintro hz
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hz
      exact (Finset.mem_filter.1 hi).2
    · intro hz
      obtain ⟨i, hi⟩ := henum z hz
      exact Finset.mem_image.2 ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ _, hi.symm ▸ hz⟩, hi⟩
  have hB : G.card = B.card := by
    rw [← hI, Finset.card_image_of_injective I sites.injective, Finset.card_image_of_injective I Fin.val_injective]
  refine ⟨B, hB, fun i hi => ?_⟩
  obtain ⟨j, hj, hjv⟩ := Finset.mem_image.1 hi
  obtain ⟨t, ht, hcell⟩ := hvisit (sites j) (Finset.mem_filter.1 hj).2
  refine ⟨t, ht, e.symm (w t), ?_, e.apply_symm_apply _⟩
  rwa [← hjv, enumeratedClosedCubeFamily, dite_eq_left j.isLt]

/-- The good-site crossing property yields the chained Laplace estimate for
any supplied strong Markov path family, after an affine placement of the
normalized cells. The overlap bound is at most the paper's five to the
dimension, and the number of cycles is exactly the stated ceiling. -/
theorem exit_laplace_from_crossing {L : Vec d → PathLaw d}
    {K : SubMarkovKernelSemigroup (Vec d)} (hM : IsStrongMarkovPathFamily L K)
    (e : Vec d ≃ₜ Vec d) (k : ℕ) (hK : (16 : ℝ) ≤ (3 : ℝ) ^ k)
    (Good : Site d → Prop) [DecidablePred Good]
    (hcross : ∀ Δ : List (Site d), IsPathFrom k Δ →
      (3 / 4 : ℝ) * 3 ^ k ≤ (Δ.toFinset.filter Good).card)
    (lam : ℝ) (hlam : 0 ≤ lam) (q : ℝ≥0∞) (hq : q ≠ ⊤)
    (hone : ∀ z, Good z → ∀ x ∈ e '' closedPartitionCube 0 z,
      ∫⁻ w, discountedStoppingWeight lam (ContinuousPath.exitTime (e '' openEnlargedPartitionCube 0 z)) w
        ∂(L x).toMeasure ≤ q)
    (x : Vec d) (hx : ‖e.symm x‖ ≤ (3 : ℝ) ^ k / 2) :
    ∫⁻ w, discountedStoppingWeight lam
        (ContinuousPath.exitTime (e '' Metric.ball (0 : Vec d) ((3 : ℝ) ^ (k + 1) / 2))) w
      ∂(L x).toMeasure ≤ q ^ ⌈(3 : ℝ) ^ k / (4 * (5 : ℝ) ^ d)⌉₊ := by
  classical
  let U₀ := Metric.ball (0 : Vec d) ((3 : ℝ) ^ (k + 1) / 2)
  let U := e '' U₀
  let E (z : Site d) := Good z ∧ closure (openEnlargedPartitionCube 0 z) ⊆
    U₀ \ Metric.closedBall (0 : Vec d) ((3 : ℝ) ^ k / 2)
  let sites := goodSiteEnum (k + 1) E
  let V (i : ℕ) := e '' enumeratedClosedCubeFamily 0 sites i
  let V' (i : ℕ) := e '' enumeratedOpenEnlargementFamily 0 sites i
  let J := ⌈(3 : ℝ) ^ k / (4 * (5 : ℝ) ^ d)⌉₊
  let N := J - 1
  let D := ⌈(1 / 4 : ℝ) * 3 ^ k⌉₊
  have hJ : 0 < J := Nat.ceil_pos.mpr (by positivity)
  have hNJ : N + 1 = J := by dsimp only [N]; omega
  have hND : N * 5 ^ d < D := by
    have hN : (N : ℝ) < (3 : ℝ) ^ k / (4 * (5 : ℝ) ^ d) :=
      Nat.lt_ceil.1 (by dsimp only [N]; omega)
    rw [lt_div_iff₀ (by positivity)] at hN
    have hD := Nat.le_ceil ((1 / 4 : ℝ) * 3 ^ k)
    have h : (N : ℝ) * (5 : ℝ) ^ d < (D : ℝ) := by linarith only [hN, hD]
    exact_mod_cast h
  have hVo i : IsOpen (V' i) := e.isOpenMap _ (isOpen_enumeratedOpenEnlargementFamily 0 sites i)
  have hU : IsOpen U := e.isOpenMap _ Metric.isOpen_ball
  have helig (i : Fin (goodSites (k + 1) E).card) : E (sites i) :=
    (Finset.mem_filter.1 ((goodSites (k + 1) E).equivFin.symm i).2).2
  have hVoU (i : ℕ) : V' i ⊆ U := by
    apply image_mono
    unfold enumeratedOpenEnlargementFamily
    split
    · rename_i hi
      exact subset_closure.trans ((helig ⟨i, hi⟩).2.trans sdiff_subset)
    · exact empty_subset _
  have hOne i : ∀ y ∈ V i,
      (∫⁻ w, discountedStoppingWeight lam (ContinuousPath.exitTime (V' i)) w ∂(L y).toMeasure) ≤ q := by
    intro y
    unfold V enumeratedClosedCubeFamily
    split
    · rename_i hi
      rw [show V' i = e '' openEnlargedPartitionCube 0 (sites ⟨i, hi⟩) from
        congrArg (e '' ·) (dite_eq_left hi)]
      exact hone _ (helig ⟨i, hi⟩).1 y
    · simp
  have hz : ∀ᵐ w ∂(L x).toMeasure, w 0 = x :=
    (mem_ae_iff_prob_eq_one (measurableSet_eq_fun
      (ContinuousPath.measurable_coordinateProcess 0) measurable_const)).2 (hM.2.2.1 x)
  have hcover : ∀ᵐ w ∂(L x).toMeasure, ContinuousPath.exitTime U w < ⊤ →
      iteratedStoppingTime (hitExitTime V V') J w ≤ ContinuousPath.exitTime U w := by
    filter_upwards [hz] with w hw hfin
    let v := (⟨e.symm, e.symm.continuous⟩ : C(Vec d, Vec d)).comp w
    have hv0 : ‖v 0‖ ≤ (3 : ℝ) ^ k / 2 := by change ‖e.symm (w 0)‖ ≤ _; rwa [hw]
    have hvfin : ContinuousPath.exitTime U₀ v < ⊤ := (normalized_exitTime_eq e U₀ w).trans_lt hfin
    obtain ⟨G, hG, htrace⟩ := exit_preExit_arc_trace k hK Good hcross v hv0 hvfin
    have henum (z : Site d) (hz : z ∈ G) : ∃ i, sites i = z := by
      obtain ⟨hg, _, hcl⟩ := htrace z hz
      exact exists_goodSiteEnum_eq E (eligible_site_inCube (hcl.trans sdiff_subset)) ⟨hg, hcl⟩
    have hvis (z : Site d) (hz : z ∈ G) :
        ∃ t : NNReal, (t : ℝ≥0∞) < ContinuousPath.exitTime U w ∧
          e.symm (w t) ∈ closedPartitionCube 0 z := by
      obtain ⟨t, ht, hcell⟩ := (htrace z hz).2.1
      exact ⟨t, ht.trans_eq (normalized_exitTime_eq e U₀ w), hcell⟩
    obtain ⟨B, hB, hBvis⟩ := exit_trace_visitFinset e sites U₀ w G henum hvis
    have hcount : D ≤ B.card := Nat.ceil_le.mpr (by rwa [← hB])
    have hstart : w 0 ∈ U := by
      refine ⟨e.symm (w 0), ?_, e.apply_symm_apply _⟩
      rw [Metric.mem_ball, dist_zero_right, hw, pow_succ]
      have hp : (0 : ℝ) < 3 ^ k := by positivity
      linarith only [hx, hp]
    rw [← hNJ]
    refine exit_restart_count V V' U hU hVoU w hstart (5 ^ d) D N ?_ ⟨B, hcount, hBvis⟩ hND
    intro i
    obtain ⟨B', hB', hh⟩ := image_enumeratedCubeFamily_overlap
      (emb := (⟨e, e.continuous⟩ : C(Vec d, Vec d))) e.injective 0 sites i
    exact ⟨B', hB'.trans (pow_le_pow_left' (by norm_num) d), hh⟩
  exact exit_lintegral_hitExit_chain hM V V'
    (measurableSet_image_enumeratedClosedCubeFamily (⟨e, e.continuous⟩ : C(Vec d, Vec d)) 0 sites)
    (isClosed_iUnion_image_enumeratedClosedCubeFamily (⟨e, e.continuous⟩ : C(Vec d, Vec d)) 0 sites)
    hVo U lam hlam q hq hOne J x hcover

end SpontaneousStochasticity.Goodexit
