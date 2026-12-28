module

public import SpontaneousStochasticity.Deductions.Interior.Stopping
import SpontaneousStochasticity.Deductions.Interior.InteriorStop
import SpontaneousStochasticity.Classical.CubeGeometry
import SpontaneousStochasticity.Exitcont.Continuity
import SpontaneousStochasticity.Resolvent.Killed.Variational
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! # Exhaustion of an open cube at a fixed time horizon -/

public section

namespace SpontaneousStochasticity.Deductions.Interior

open Brown Filter Homogenization MarkovProcess MeasureTheory Metric PathResults Resolvent Set
open scoped ENNReal NNReal Topology

variable {d : ℕ}

private theorem trunc_exit_tendsto_left (z : Vec d) (r : ℝ)
    (t : ℝ≥0) (w : ContinuousPath (Vec d)) :
    Tendsto (fun b : ℝ => ContinuousPath.exitTimeTrunc (openCube z b) t w)
      (𝓝[<] r) (𝓝 (ContinuousPath.exitTimeTrunc (openCube z r) t w)) := by
  have he (b : ℝ) : ContinuousPath.exitTimeTrunc (openCube z b) t w =
      (min (ContinuousPath.exitTime (openCube z b) w) (t : ℝ≥0∞)).toNNReal :=
    (ENNReal.toNNReal_coe _).symm.trans
      (congrArg ENNReal.toNNReal (ContinuousPath.coe_exitTimeTrunc (openCube z b) t w))
  simp_rw [he]
  have h := (Exitcont.continuousWithinAt_cube_exitTime_left z w r).tendsto
  exact (ENNReal.tendsto_toNNReal (ne_top_of_le_ne_top ENNReal.coe_ne_top
    (min_le_right _ _))).comp (h.min tendsto_const_nhds)

/-- Proposition 7.8. The bounded stopping identity extends to the original
cube by taking increasing concentric cubes. -/
theorem weak_stop_cube (dyn : dynkinStmt) (hd : 2 ≤ d) {h : Yaglom.SmoothStream d}
    {ν : Ioi (0 : ℝ)} {L : Family d} (hL : markovFamily L) (hX : IsDiffusion h ν L)
    (z : Vec d) {r a : ℝ} (hr : 0 < r) (ha : 0 < a) {f u : Vec d → ℝ}
    (hu : represents (openCube z r) ν a h.1 f u) (hf : Continuous f) (hfc : HasCompactSupport f)
    (x : openCube z r) (t : ℝ≥0) :
    u x = ∫ w, payoff a u f (ContinuousPath.exitTimeTrunc (openCube z r) t w) w ∂(L x).toMeasure := by
  let Q := openCube z r
  let μ := (L x).toMeasure
  let S b := ContinuousPath.exitTimeTrunc (openCube z b) t
  let J (b : ℝ) (w : ContinuousPath (Vec d)) := payoff a u f (S b w) w
  have hopen (b : ℝ) := (killed_openCube_domain z b).isOpen
  have hQc := (killed_openCube_domain z r).isBoundedDomain.isBounded.isCompact_closure
  have huc : HasCompactSupport u :=
    hQc.of_isClosed_subset isClosed_closure (closure_mono fun y hy =>
      by_contra fun hn => hy (hu.2.1 y hn))
  obtain ⟨A, hA⟩ := huc.exists_bound_of_continuous hu.1
  obtain ⟨B, hB⟩ := hfc.exists_bound_of_continuous hf
  have hx : dist (x : Vec d) z < r / 2 := by
    simpa only [SpontaneousStochasticity.Classical.openCube_eq_supBall z hr, mem_ball] using x.2
  have he : ∀ᶠ b in 𝓝[<] r, u x = ∫ w, J b w ∂μ := by
    have hbEvt : ∀ᶠ b in 𝓝[<] r, max 0 (2 * dist (x : Vec d) z) < b :=
      nhdsWithin_le_nhds (Ioi_mem_nhds (max_lt hr (by linarith)))
    filter_upwards [self_mem_nhdsWithin, hbEvt] with b hb hb'
    have hpos : 0 < b := (le_max_left _ _).trans_lt hb'
    have hbr : b < r := hb
    let δ : Ioi (0 : ℝ) := ⟨(r - b) / 4, div_pos (sub_pos.mpr hbr) (by norm_num)⟩
    have hxV : x.1 ∈ openCube z b := by
      rw [SpontaneousStochasticity.Classical.openCube_eq_supBall z hpos, mem_ball]
      have := (le_max_right 0 (2 * dist (x : Vec d) z)).trans_lt hb'
      linarith
    have hmargin (y : Vec d) (hy : y ∈ closure (openCube z b)) : closedBall y δ.1 ⊆ Q := by
      rw [SpontaneousStochasticity.Classical.closure_openCube_eq_supClosedBall z hpos,
        mem_closedBall] at hy
      intro q hq
      rw [mem_closedBall] at hq
      change q ∈ openCube z r
      rw [SpontaneousStochasticity.Classical.openCube_eq_supBall z hr, mem_ball]
      exact (dist_triangle q y z).trans_lt (by dsimp only [δ] at hq; linarith)
    exact weak_stop_interior dyn hd hL hX (hopen r) hQc (hopen b) δ hmargin ha hu hf hfc
      ⟨x.1, hxV⟩ t
  have htend : Tendsto (fun b => ∫ w, J b w ∂μ) (𝓝[<] r) (𝓝 (∫ w, J r w ∂μ)) := by
    apply tendsto_integral_filter_of_dominated_convergence (fun _ => A + (t : ℝ) * B)
    · exact Eventually.of_forall fun b =>
        (payoff_at_stop_measurable (a := a) hu.1.measurable hf.measurable (hopen b) t).aestronglyMeasurable
    · exact Eventually.of_forall fun b => Eventually.of_forall fun w =>
        payoff_bound ha.le hA hB (ContinuousPath.exitTimeTrunc_le (openCube z b) t w) w
    · exact integrable_const _
    · exact Eventually.of_forall fun w =>
        (payoff_continuous hu.1 hf a w).continuousAt.tendsto.comp (trunc_exit_tendsto_left z r t w)
  exact tendsto_nhds_unique (tendsto_const_nhds.congr' he) htend

end SpontaneousStochasticity.Deductions.Interior
