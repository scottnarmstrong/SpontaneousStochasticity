module

public import SpontaneousStochasticity.Interfaces.Killedgraph
public import SpontaneousStochasticity.Interfaces.Invariance
public import SpontaneousStochasticity.Interfaces.Pathmod
import all SpontaneousStochasticity.Killedgraph.Continuity
import SpontaneousStochasticity.Killedgraph.Density
import SpontaneousStochasticity.Killedgraph.Generator
import SpontaneousStochasticity.Killedgraph.Selected
import SpontaneousStochasticity.Resolvent.Killed.Variational
import MarkovProcess.Semigroup.OrbitContinuity

/-! # Strong continuity from the contraction inequality -/

public section

namespace SpontaneousStochasticity.Deductions.Invariant

open Filter Homogenization MarkovProcess MarkovProcess.Semigroup MeasureTheory Set TopologicalSpace
open Interfaces.Event Interfaces.Invariance Interfaces.Killedgraph Interfaces.Pathmod
open Killedgraph
open scoped BoundedContinuousFunction ENNReal NNReal RealInnerProductSpace Topology

variable {d : ℕ}

/-- The scalar pairing of a killed orbit with its initial compact continuous
test tends to the squared norm of the test. -/
private theorem killed_pairing_tendsto (L : Vec d → PathLaw d) (hL : Measurable L)
    (hInv : hasDissipationLebesgueInvariance L) (Q : Opens (Vec d))
    (hstart : ∀ x, ∀ᵐ w ∂(L x).toMeasure, (w : ContinuousPath (Vec d)) 0 = x)
    (u : ScalarL2 (Q : Set (Vec d))) (f : Vec d →ᵇ ℝ) (hf : HasCompactSupport f)
    (hfu : (⇑f : Vec d → ℝ) =ᵐ[volume.restrict (Q : Set (Vec d))] u) :
    Tendsto (fun t => inner ℝ (killedgraphOperator L hL hInv Q t u) u)
      (𝓝 0) (𝓝 (‖u‖ ^ 2)) := by
  let μ := volume.restrict (Q : Set (Vec d))
  let T := killedgraphOperator L hL hInv Q
  let F (t : ℝ≥0) (x : Vec d) := ∫ w in {w : ContinuousPath (Vec d) |
    (t : ℝ≥0∞) < ContinuousPath.exitTime (Q : Set _) w}, f (w t) ∂(L x).toMeasure
  have hp (t : ℝ≥0) : inner ℝ (T t u) u = ∫ x, f x * F t x ∂μ := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [killedgraphOperator_ae_rep L hL hInv Q t u f.continuous.measurable hfu,
      hfu] with x hx hfx
    rw [Real.inner_apply, hx.2, ← hfx, mul_comm]
  have hlim : Tendsto (fun t : ℝ≥0 => ∫ x, f x * F t x ∂μ) (𝓝 0)
      (𝓝 (∫ x, f x * f x ∂μ)) := by
    apply tendsto_integral_filter_of_dominated_convergence (fun x => ‖f x‖ * ‖f‖)
    · exact Eventually.of_forall fun t => (f.continuous.measurable.mul
        (measurable_killedgraph_setIntegral L hL Q t f.continuous.measurable)).aestronglyMeasurable
    · refine Eventually.of_forall fun t => ae_of_all _ fun x => ?_
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (norm_killedgraph_observation_le L Q f t x) (norm_nonneg _)
    · exact ((f.continuous.integrable_of_hasCompactSupport hf).norm.mul_const _).restrict
    · filter_upwards [ae_restrict_mem Q.isOpen.measurableSet] with x hx
      exact tendsto_const_nhds.mul (killedgraph_observation_tendsto_zero L Q f hx (hstart x))
  have hsq : ‖u‖ ^ 2 = ∫ x, f x * f x ∂μ := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    exact integral_congr_ae (hfu.mono fun x hx => by
      change inner ℝ (u x) (u x) = f x * f x
      rw [Real.inner_apply, ← hx])
  change Tendsto (fun t => inner ℝ (T t u) u) (𝓝 0) (𝓝 (‖u‖ ^ 2))
  simp_rw [hp, hsq]
  exact hlim

/-- The Hilbert space contraction inequality upgrades convergence of the
scalar pairing to strong convergence at time zero. -/
private theorem killed_tendsto_compact (L : Vec d → PathLaw d) (hL : Measurable L)
    (hInv : hasDissipationLebesgueInvariance L) (Q : Opens (Vec d))
    (hstart : ∀ x, ∀ᵐ w ∂(L x).toMeasure, (w : ContinuousPath (Vec d)) 0 = x)
    (u : ScalarL2 (Q : Set (Vec d))) (f : Vec d →ᵇ ℝ) (hf : HasCompactSupport f)
    (hfu : (⇑f : Vec d → ℝ) =ᵐ[volume.restrict (Q : Set (Vec d))] u) :
    Tendsto (fun t => killedgraphOperator L hL hInv Q t u) (𝓝 0) (𝓝 u) := by
  let T := killedgraphOperator L hL hInv Q
  have hp := killed_pairing_tendsto L hL hInv Q hstart u f hf hfu
  have hsmall : Tendsto (fun t => 2 * ‖u‖ ^ 2 - 2 * inner ℝ (T t u) u) (𝓝 0) (𝓝 0) := by
    have hz : (2 * ‖u‖ ^ 2 - 2 * ‖u‖ ^ 2 : ℝ) = 0 := sub_self _
    rw [← hz]
    exact (tendsto_const_nhds (x := 2 * ‖u‖ ^ 2)).sub
      ((tendsto_const_nhds (x := (2 : ℝ))).mul hp)
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine tendsto_zero_of_nonneg_sq_le (fun _ => norm_nonneg _) (fun t => ?_) hsmall
  have hT : ‖T t‖ ≤ 1 := norm_killedgraphOperator_le L hL hInv Q t
  have hnorm : ‖T t u‖ ≤ ‖u‖ :=
    ((T t).le_opNorm u).trans (by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hT (norm_nonneg u))
  have hs := pow_le_pow_left₀ (norm_nonneg _) hnorm 2
  change ‖T t u - u‖ ^ 2 ≤ 2 * ‖u‖ ^ 2 - 2 * inner ℝ (T t u) u
  rw [norm_sub_sq_real]
  linarith only [hs]

private theorem killed_tendsto (L : Vec d → PathLaw d) (hL : Measurable L)
    (hInv : hasDissipationLebesgueInvariance L) (Q : Opens (Vec d))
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
  have ht := killed_tendsto_compact L hL hInv Q hstart v F hf hv.symm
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

/-- Lemma 10.3. The selected killed kernel extends uniquely to a strongly
continuous contraction semigroup on the real L² space of a cube. -/
theorem killedL2SemigroupExistsUniqueStmt_cond (h_invariance : dissInvarianceStmt)
    (h_future : limitMarkovFutureLawStmt) :
    killedL2SemigroupExistsUniqueStmt := by
  intro d hd gamma hg cells Aop Astar Adiss hA L hsign hsel hcompact j _ reverse M signed
  let Q := triadicCube d M
  have hL := measurable_killedgraph_selectedLaw hd hg (hsel signed)
  have hInv := killedgraph_selected_invariance_cond h_invariance hd hg hA L hsign hcompact signed
  have hstart := killedgraph_selected_initial hd hg (hsel signed)
  let T := killedgraphOperator (L signed) hL hInv Q
  have hzero : T 0 = 1 := killedgraphOperator_zero _ _ _ _ hstart
  have hadd := killedgraphOperator_add_cond h_future hd hg hA L hsel hcompact signed hL hInv Q
  have hnorm := norm_killedgraphOperator_le (L signed) hL hInv Q
  have hcont := continuous_orbit_of_tendsto_zero
    T hadd hnorm (killed_tendsto _ _ _ _ hstart)
  have hOrb := killedgraphOperator_isL2PathOrbit (L signed) hL hInv Q
  refine ⟨T, ⟨hzero, hadd, hnorm, fun f => ⟨hcont f, hOrb f⟩⟩, ?_⟩
  intro S hS
  funext t
  ext f : 1
  exact congrFun (killedgraph_orbit_unique (hS.2.2.2 f).2 (hOrb f)) t

end SpontaneousStochasticity.Deductions.Invariant
