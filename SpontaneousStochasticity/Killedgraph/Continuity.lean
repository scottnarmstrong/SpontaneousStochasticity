module

public import SpontaneousStochasticity.Killedgraph.Operator
import SpontaneousStochasticity.Killedgraph.Density
import SpontaneousStochasticity.Killedgraph.Generator
import SpontaneousStochasticity.Killedgraph.Selected
import SpontaneousStochasticity.Resolvent.Killed.Variational
import MarkovProcess.Killed.Kernel
import MarkovProcess.Semigroup.OrbitContinuity
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! # Strong continuity of the killed L² semigroup -/

public section

namespace SpontaneousStochasticity.Killedgraph

open Filter Homogenization MarkovProcess MarkovProcess.Semigroup MeasureTheory Set TopologicalSpace
open Interfaces.Event Interfaces.Invariance Interfaces.Killedgraph Interfaces.Pathmod
open scoped BoundedContinuousFunction ENNReal NNReal RealInnerProductSpace Topology

variable {d : ℕ}

private theorem killedgraph_integral_zero (L : Vec d → PathLaw d) (Q : Opens (Vec d))
    {x : Vec d} (hx : x ∈ (Q : Set (Vec d)))
    (hstart : ∀ᵐ w ∂(L x).toMeasure, (w : ContinuousPath (Vec d)) 0 = x)
    (f : Vec d → ℝ) :
    (∫ w in {w : ContinuousPath (Vec d) | (0 : ℝ≥0∞) < ContinuousPath.exitTime (Q : Set _) w},
      f (w 0) ∂(L x).toMeasure) = f x := by
  let B := {w : ContinuousPath (Vec d) | (0 : ℝ≥0∞) < ContinuousPath.exitTime (Q : Set _) w}
  change (∫ w in B, f (w 0) ∂(L x).toMeasure) = f x
  have hAll : ∀ᵐ w ∂(L x).toMeasure, w ∈ B :=
    hstart.mono fun w hw =>
      (ContinuousPath.exitTime_pos_iff _ Q.isOpen w).mpr (hw.symm ▸ hx)
  rw [Measure.restrict_eq_self_of_ae_mem hAll]
  calc
    (∫ w, f (w 0) ∂(L x).toMeasure) = ∫ _, f x ∂(L x).toMeasure :=
      integral_congr_ae (hstart.mono fun w hw => congrArg f hw)
    _ = f x := by simp

private theorem killedgraphOperator_zero (L : Vec d → PathLaw d) (hL : Measurable L)
    (hInv : hasDissipationLebesgueInvariance L) (Q : Opens (Vec d))
    (hstart : ∀ x, ∀ᵐ w ∂(L x).toMeasure, (w : ContinuousPath (Vec d)) 0 = x) :
    killedgraphOperator L hL hInv Q 0 = 1 := by
  ext u : 1
  apply Lp.ext
  filter_upwards [killedgraphOperator_ae_rep L hL hInv Q 0 u
    (Lp.stronglyMeasurable u).measurable EventuallyEq.rfl,
    ae_restrict_mem Q.isOpen.measurableSet] with x hx hxQ
  change killedgraphOperator L hL hInv Q 0 u x = u x
  exact hx.2.trans (killedgraph_integral_zero L Q hxQ (hstart x) u)

private theorem norm_killedgraph_observation_le (L : Vec d → PathLaw d)
    (Q : Opens (Vec d)) (f : Vec d →ᵇ ℝ) (t : ℝ≥0) (x : Vec d) :
    ‖∫ w in {w : ContinuousPath (Vec d) | (t : ℝ≥0∞) < ContinuousPath.exitTime (Q : Set _) w},
      f (w t) ∂(L x).toMeasure‖ ≤ ‖f‖ := by
  let B := {w : ContinuousPath (Vec d) | (t : ℝ≥0∞) < ContinuousPath.exitTime (Q : Set _) w}
  have hB := ContinuousPath.measurableSet_lt_exitTime (Q : Set (Vec d)) Q.isOpen t
  change ‖∫ w in B, f (w t) ∂(L x).toMeasure‖ ≤ _
  rw [← integral_indicator hB]
  have hBound : ∀ᵐ w ∂(L x).toMeasure, ‖B.indicator (fun w => f (w t)) w‖ ≤ ‖f‖ := by
    refine ae_of_all _ fun w => ?_
    by_cases hw : w ∈ B
    · rw [indicator_of_mem hw]
      exact f.norm_coe_le_norm _
    · rw [indicator_of_notMem hw, norm_zero]
      exact norm_nonneg _
  exact (norm_integral_le_of_norm_le_const hBound).trans (by simp)

private theorem killedgraph_observation_tendsto_zero (L : Vec d → PathLaw d)
    (Q : Opens (Vec d)) (f : Vec d →ᵇ ℝ) {x : Vec d} (hx : x ∈ (Q : Set (Vec d)))
    (hstart : ∀ᵐ w ∂(L x).toMeasure, (w : ContinuousPath (Vec d)) 0 = x) :
    Tendsto (fun t : ℝ≥0 => ∫ w in {w : ContinuousPath (Vec d) |
      (t : ℝ≥0∞) < ContinuousPath.exitTime (Q : Set _) w},
      f (w t) ∂(L x).toMeasure) (𝓝 0) (𝓝 (f x)) := by
  let B (t : ℝ≥0) := {w : ContinuousPath (Vec d) |
    (t : ℝ≥0∞) < ContinuousPath.exitTime (Q : Set _) w}
  have hB (t : ℝ≥0) : MeasurableSet (B t) :=
    ContinuousPath.measurableSet_lt_exitTime _ Q.isOpen t
  change Tendsto (fun t => ∫ w in B t, f (w t) ∂(L x).toMeasure) (𝓝 0) (𝓝 (f x))
  have hEq (t : ℝ≥0) : (∫ w in B t, f (w t) ∂(L x).toMeasure) =
      ∫ w, (B t).indicator (fun w => f (w t)) w ∂(L x).toMeasure :=
    (integral_indicator (hB t)).symm
  simp_rw [hEq]
  rw [← show (∫ _ : ContinuousPath (Vec d), f x ∂(L x).toMeasure) = f x by simp]
  apply tendsto_integral_filter_of_dominated_convergence (fun _ => ‖f‖)
  · refine Eventually.of_forall fun t => ?_
    exact ((f.continuous.measurable.comp
      (ContinuousPath.measurable_coordinateProcess t)).indicator (hB t)).aestronglyMeasurable
  · refine Eventually.of_forall fun t => ae_of_all _ fun w => ?_
    by_cases hw : w ∈ B t
    · rw [indicator_of_mem hw]
      exact f.norm_coe_le_norm _
    · rw [indicator_of_notMem hw, norm_zero]
      exact norm_nonneg _
  · exact integrable_const _
  · filter_upwards [hstart] with w hw
    have hpos : (0 : ℝ≥0∞) < ContinuousPath.exitTime (Q : Set _) w :=
      (ContinuousPath.exitTime_pos_iff _ Q.isOpen w).mpr (hw.symm ▸ hx)
    have hBnear : ∀ᶠ t : ℝ≥0 in 𝓝 0, w ∈ B t := by
      have hcoe : Tendsto (fun t : ℝ≥0 => (t : ℝ≥0∞)) (𝓝 0) (𝓝 (0 : ℝ≥0∞)) :=
        by simpa only [ENNReal.coe_zero] using ENNReal.continuous_coe.tendsto (0 : ℝ≥0)
      exact (tendsto_order.mp hcoe).2 _ hpos
    have ht := (f.continuous.comp w.continuous).tendsto (0 : ℝ≥0)
    rw [Function.comp_apply, hw] at ht
    exact ht.congr' (hBnear.mono fun t ht => (indicator_of_mem ht _).symm)

private theorem killedgraphOperator_tendsto_compact (L : Vec d → PathLaw d) (hL : Measurable L)
    (hInv : hasDissipationLebesgueInvariance L) (Q : Opens (Vec d))
    [IsFiniteMeasure (volume.restrict (Q : Set (Vec d)))]
    (hstart : ∀ x, ∀ᵐ w ∂(L x).toMeasure, (w : ContinuousPath (Vec d)) 0 = x)
    (u : ScalarL2 (Q : Set (Vec d))) (f : Vec d →ᵇ ℝ)
    (hfu : (⇑f : Vec d → ℝ) =ᵐ[volume.restrict (Q : Set (Vec d))] u) :
    Tendsto (fun t => killedgraphOperator L hL hInv Q t u) (𝓝 0) (𝓝 u) := by
  let μ := volume.restrict (Q : Set (Vec d))
  let T := killedgraphOperator L hL hInv Q
  let F (t : ℝ≥0) (x : Vec d) := ∫ w in {w : ContinuousPath (Vec d) |
    (t : ℝ≥0∞) < ContinuousPath.exitTime (Q : Set _) w}, f (w t) ∂(L x).toMeasure
  have hn (t : ℝ≥0) : ‖T t u - u‖ ^ 2 = ∫ x, (F t x - f x) ^ 2 ∂μ := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_sub (T t u) u,
      killedgraphOperator_ae_rep L hL hInv Q t u f.continuous.measurable hfu, hfu]
      with x hsub hx hfx
    rw [Real.inner_apply, hsub, Pi.sub_apply, hx.2, ← hfx, pow_two]
  have hlim : Tendsto (fun t : ℝ≥0 => ∫ x, (F t x - f x) ^ 2 ∂μ) (𝓝 0) (𝓝 0) := by
    rw [← show (∫ _ : Vec d, (0 : ℝ) ∂μ) = 0 from integral_zero (Vec d) ℝ]
    apply tendsto_integral_filter_of_dominated_convergence (fun _ => (2 * ‖f‖) ^ 2)
    · refine Eventually.of_forall fun t => ?_
      exact (((measurable_killedgraph_setIntegral L hL Q t f.continuous.measurable).sub
        f.continuous.measurable).pow_const 2).aestronglyMeasurable
    · refine Eventually.of_forall fun t => ae_of_all _ fun x => ?_
      rw [norm_pow]
      apply pow_le_pow_left₀ (norm_nonneg _)
      calc
        ‖F t x - f x‖ ≤ ‖F t x‖ + ‖f x‖ := norm_sub_le _ _
        _ ≤ 2 * ‖f‖ := by
          rw [two_mul]
          exact add_le_add (norm_killedgraph_observation_le L Q f t x) (f.norm_coe_le_norm x)
    · exact integrable_const _
    · filter_upwards [ae_restrict_mem Q.isOpen.measurableSet] with x hx
      have h := killedgraph_observation_tendsto_zero L Q f hx (hstart x)
      simpa only [sub_self, zero_pow (by decide : 2 ≠ 0)] using (h.sub (tendsto_const_nhds (x := f x))).pow 2
  rw [tendsto_iff_norm_sub_tendsto_zero]
  exact tendsto_zero_of_nonneg_sq_le (fun _ => norm_nonneg _) (fun t => (hn t).le) hlim

private theorem killedgraphOperator_tendsto (L : Vec d → PathLaw d) (hL : Measurable L)
    (hInv : hasDissipationLebesgueInvariance L) (Q : Opens (Vec d))
    [IsFiniteMeasure (volume.restrict (Q : Set (Vec d)))]
    (hstart : ∀ x, ∀ᵐ w ∂(L x).toMeasure, (w : ContinuousPath (Vec d)) 0 = x)
    (u : ScalarL2 (Q : Set (Vec d))) :
    Tendsto (fun t => killedgraphOperator L hL hInv Q t u) (𝓝 0) (𝓝 u) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hδ : 0 < ε / 4 := by positivity
  obtain ⟨v, hdist, f, hf, _, hv⟩ := Metric.dense_iff.mp
    (killedgraph_dense_compact_tests Q) u (ε / 4) hδ
  let F : Vec d →ᵇ ℝ :=
    (⟨f, hf⟩ : CompactlySupportedContinuousMap (Vec d) ℝ).toBoundedContinuousFunction
  have ht := killedgraphOperator_tendsto_compact L hL hInv Q hstart v F hv.symm
  filter_upwards [Metric.tendsto_nhds.mp ht (ε / 4) hδ] with t ht
  let T := killedgraphOperator L hL hInv Q t
  rw [Metric.mem_ball] at hdist
  change dist (T v) v < ε / 4 at ht
  have hT : dist (T u) (T v) ≤ dist u v := by
    refine (T.dist_le_opNorm u v).trans ?_
    simpa only [one_mul] using mul_le_mul_of_nonneg_right
      (norm_killedgraphOperator_le L hL hInv Q t) (dist_nonneg (x := u) (y := v))
  calc
    dist (T u) u ≤ dist (T u) (T v) + dist (T v) v + dist v u := dist_triangle4 _ _ _ _
    _ < ε := by rw [dist_comm u v] at hT; linarith only [hT, hdist, ht, hε]

/-- The selected killed kernel extends uniquely to a strongly continuous contraction
semigroup. -/
theorem killedL2SemigroupExistsUniqueStmt_cond (h_invariance : dissInvarianceStmt)
    (h_future : limitMarkovFutureLawStmt) :
    killedL2SemigroupExistsUniqueStmt := by
  intro d hd gamma hg cells Aop Astar Adiss hA L hsign hsel hcompact j _ reverse M signed
  let Q := triadicCube d M
  let : IsFiniteMeasure (volume.restrict (Q : Set (Vec d))) :=
    (Resolvent.killed_openCube_domain (0 : Vec d) ((3 : ℝ) ^ M.val)).isFiniteMeasure_restrict_volume
  have hL := measurable_killedgraph_selectedLaw hd hg (hsel signed)
  have hInv := killedgraph_selected_invariance_cond h_invariance hd hg hA L hsign hcompact signed
  have hstart := killedgraph_selected_initial hd hg (hsel signed)
  let T := killedgraphOperator (L signed) hL hInv Q
  have hzero : T 0 = 1 := killedgraphOperator_zero _ _ _ _ hstart
  have hadd := killedgraphOperator_add_cond h_future hd hg hA L hsel hcompact signed hL hInv Q
  have hnorm := norm_killedgraphOperator_le (L signed) hL hInv Q
  have hcont := continuous_orbit_of_tendsto_zero
    T hadd hnorm (killedgraphOperator_tendsto _ _ _ _ hstart)
  have hOrb := killedgraphOperator_isL2PathOrbit (L signed) hL hInv Q
  refine ⟨T, ⟨hzero, hadd, hnorm, fun f => ⟨hcont f, hOrb f⟩⟩, ?_⟩
  intro S hS
  funext t
  ext f : 1
  exact congrFun (killedgraph_orbit_unique (hS.2.2.2 f).2 (hOrb f)) t

end SpontaneousStochasticity.Killedgraph
