module

public import SpontaneousStochasticity.Deductions.InterfacesCurrents
public import SpontaneousStochasticity.Interfaces.Invariance
import all SpontaneousStochasticity.Killedgraph.Operator
import MarkovProcess.Kernel.Lp
import SpontaneousStochasticity.Killedgraph.Density
import SpontaneousStochasticity.Killedgraph.Generator
import SpontaneousStochasticity.Killedgraph.Selected
import SpontaneousStochasticity.Resolvent.Killed.Variational
public import SpontaneousStochasticity.Statements.Defs.IsStrongMarkovPathFamily
import SpontaneousStochasticity.Markov.PathRestart
import SpontaneousStochasticity.Interfaces.Markov
import MarkovProcess.Continuity.DenseTimeContinuousExtension
import MarkovProcess.Path.Stopping
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Measure.HasOuterApproxClosedProd
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import MarkovProcess.Killed.Kernel
import MarkovProcess.Semigroup.OrbitContinuity
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! # Strong continuity of the killed L² semigroup -/

public section

namespace SpontaneousStochasticity.Deductions.Graph

open Killedgraph Filter Homogenization MarkovProcess MarkovProcess.Semigroup MeasureTheory ProbabilityTheory Set TopologicalSpace
open Interfaces.Event Interfaces.Invariance Interfaces.Killedgraph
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
  have hinner (t : ℝ≥0) : inner ℝ (u - T t u) u = ∫ x, (f x - F t x) * f x ∂μ := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_sub u (T t u),
      killedgraphOperator_ae_rep L hL hInv Q t u f.continuous.measurable hfu, hfu]
      with x hsub hx hfx
    rw [Real.inner_apply, hsub, Pi.sub_apply, hx.2, ← hfx, mul_comm]
  have hlim : Tendsto (fun t : ℝ≥0 => ∫ x, (f x - F t x) * f x ∂μ) (𝓝 0) (𝓝 0) := by
    rw [← show (∫ _ : Vec d, (0 : ℝ) ∂μ) = 0 from integral_zero (Vec d) ℝ]
    apply tendsto_integral_filter_of_dominated_convergence (fun _ => (2 * ‖f‖) * ‖f‖)
    · refine Eventually.of_forall fun t => ?_
      exact ((f.continuous.measurable.sub
        (measurable_killedgraph_setIntegral L hL Q t f.continuous.measurable)).mul
          f.continuous.measurable).aestronglyMeasurable
    · refine Eventually.of_forall fun t => ae_of_all _ fun x => ?_
      rw [norm_mul, two_mul]
      exact mul_le_mul ((norm_sub_le _ _).trans
        (add_le_add (f.norm_coe_le_norm x) (norm_killedgraph_observation_le L Q f t x)))
        (f.norm_coe_le_norm x) (norm_nonneg _) (by positivity)
    · exact integrable_const _
    · filter_upwards [ae_restrict_mem Q.isOpen.measurableSet] with x hx
      have h := killedgraph_observation_tendsto_zero L Q f hx (hstart x)
      simpa only [sub_self, zero_mul] using ((tendsto_const_nhds (x := f x)).sub h).mul_const (f x)
  have hcontract (t : ℝ≥0) : ‖T t u‖ ≤ ‖u‖ :=
    ((T t).le_opNorm u).trans (by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right
        (norm_killedgraphOperator_le L hL hInv Q t) (norm_nonneg u))
  rw [tendsto_iff_norm_sub_tendsto_zero]
  change Tendsto (fun t => ‖T t u - u‖) (𝓝 0) (𝓝 0)
  refine tendsto_zero_of_nonneg_sq_le (r := fun t => 2 * ∫ x, (f x - F t x) * f x ∂μ)
    (fun _ => norm_nonneg _) (fun t => ?_) ?_
  · rw [← hinner, norm_sub_sq_real, inner_sub_left, real_inner_self_eq_norm_sq]
    linarith only [pow_le_pow_left₀ (norm_nonneg _) (hcontract t) 2]
  · simpa only [mul_zero] using hlim.const_mul 2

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

private theorem killedEndpointKernel_add (L : Vec d → PathLaw d) (hL : Measurable L)
    (Q : Opens (Vec d)) {K : SubMarkovKernelSemigroup (Vec d)}
    (hMarkov : IsStrongMarkovPathFamily L K) (s t : ℝ≥0) :
    killedgraphEndpointKernel L hL Q (s + t) =
      (killedgraphEndpointKernel L hL Q t).comp (killedgraphEndpointKernel L hL Q s) := by
  refine Kernel.ext fun x => Measure.ext fun B hB => ?_
  let E := ContinuousPath.killedEvent (Q : Set (Vec d)) t B
  have hE : MeasurableSet E := ContinuousPath.measurableSet_killedEvent _ Q.isOpen t hB
  have hshift := ContinuousPath.measurable_shift_fixed (alpha := Vec d) s
  have hEval : Measurable (fun w : ContinuousPath (Vec d) => w s) :=
    ContinuousPath.measurable_coordinateProcess s
  have hrestart := congrArg (fun μ : Measure (ContinuousPath (Vec d)) => μ E)
    (Markov.deterministic_restart_of_isStrongMarkovPathFamily hMarkov x s _
      (ContinuousPath.measurableSet_lt_exitTime_canonicalFiltration _ Q.isOpen s))
  rw [Measure.map_apply hshift hE, Measure.restrict_apply (hshift hE),
    Measure.bind_apply hE (Kernel.aemeasurable _)] at hrestart
  rw [killedgraphEndpointKernel_apply _ _ _ _ _ hB, ContinuousPath.killedEvent_add,
    Kernel.comp_apply' _ _ _ hB]
  simp_rw [killedgraphEndpointKernel_apply _ _ _ t _ hB]
  have hm : Measurable (fun y => (L y).toMeasure E) :=
    (Measure.measurable_coe hE).comp (measurable_subtype_coe.comp hL)
  change _ = ∫⁻ y, (L y).toMeasure E ∂killedgraphEndpointKernel L hL Q s x
  rw [killedgraphEndpointKernel_eq_map, lintegral_map hm hEval]
  simpa only [Kernel.comap_apply, ContinuousPath.eval_apply, Markov.selectedPathKernel_apply]
    using hrestart

private theorem killedOperator_add (L : Vec d → PathLaw d) (hL : Measurable L)
    (hInv : hasDissipationLebesgueInvariance L) (Q : Opens (Vec d))
    {K : SubMarkovKernelSemigroup (Vec d)} (hMarkov : IsStrongMarkovPathFamily L K)
    (s t : ℝ≥0) :
    killedgraphOperator L hL hInv Q (s + t) =
      (killedgraphOperator L hL hInv Q s).comp (killedgraphOperator L hL hInv Q t) := by
  let : Fact (1 ≤ (2 : ℝ≥0)) := ⟨by norm_num⟩
  let K := killedgraphEndpointKernel L hL Q
  let T := killedgraphOperator L hL hInv Q
  have hK : K (s + t) = (K t).comp (K s) :=
    killedEndpointKernel_add L hL Q hMarkov s t
  ext u : 1
  apply Lp.ext
  have hrep (a : ℝ≥0) (v : ScalarL2 (Q : Set (Vec d))) :
      T a v =ᵐ[volume.restrict (Q : Set (Vec d))] kernelIntegral (K a) v :=
    coeFn_kernelLpFinite (volume.restrict (Q : Set (Vec d))) (K a)
      (killedgraphEndpointKernel_isSubMarkov L hL Q a)
      (killedgraphEndpointKernel_subinvariant L hL hInv Q a) 2 v
  refine (hrep (s + t) u).trans ?_
  have hcomp : kernelIntegral (K (s + t)) u =ᵐ[volume.restrict (Q : Set (Vec d))]
      kernelIntegral (K s) (kernelIntegral (K t) u) := by
    filter_upwards [killedgraph_ae_integrable_kernel L hL hInv Q (s + t)
      (Lp.stronglyMeasurable u).measurable (Lp.memLp u)] with x hx
    change Integrable (⇑u) (K (s + t) x) at hx
    rw [hK] at hx
    rw [kernelIntegral, hK]
    exact Kernel.integral_comp hx
  exact hcomp.trans ((kernelIntegral_congr_ae
    (killedgraphEndpointKernel_subinvariant L hL hInv Q s) (hrep t u).symm).trans
    (hrep s (T t u)).symm)

/-- For a selected sample, invariance, deterministic restart and continuity
at time zero yield the unique killed contraction semigroup. -/
theorem killed_semigroup_at_sample (hd : 2 ≤ d) {γ : ℝ}
    (hg : 0 < γ ∧ γ ≤ 1 / 32)
    {A : Set (ShellSequence d)} (hA : A ⊆ OmegaReg d γ)
    (L : A → Vec d → PathLaw d) (hsel : selectedOnEvent hd hg hA L)
    (j : A) (hInv : hasDissipationLebesgueInvariance (L j)) (M : ℕ+)
    (hMarkov : ∃ K : SubMarkovKernelSemigroup (Vec d), IsStrongMarkovPathFamily (L j) K) :
    ∃! S, isKilledL2Semigroup (L j) (triadicCube d M) S := by
  let Q := triadicCube d M
  let : IsFiniteMeasure (volume.restrict (Q : Set (Vec d))) :=
    (Resolvent.killed_openCube_domain (0 : Vec d) ((3 : ℝ) ^ M.val)).isFiniteMeasure_restrict_volume
  have hL := measurable_killedgraph_selectedLaw hd hg (hsel j)
  have hstart := killedgraph_selected_initial hd hg (hsel j)
  let T := killedgraphOperator (L j) hL hInv Q
  have hzero : T 0 = 1 := killedgraphOperator_zero _ _ _ _ hstart
  obtain ⟨K, hMarkov⟩ := hMarkov
  have hadd := killedOperator_add (L j) hL hInv Q hMarkov
  have hnorm := norm_killedgraphOperator_le (L j) hL hInv Q
  have hcont := continuous_orbit_of_tendsto_zero
    T hadd hnorm (killedgraphOperator_tendsto _ _ _ _ hstart)
  have hOrb := killedgraphOperator_isL2PathOrbit (L j) hL hInv Q
  refine ⟨T, ⟨hzero, hadd, hnorm, fun f => ⟨hcont f, hOrb f⟩⟩, ?_⟩
  intro S hS
  funext t
  ext f : 1
  exact congrFun (killedgraph_orbit_unique (hS.2.2.2 f).2 (hOrb f)) t

end SpontaneousStochasticity.Deductions.Graph
