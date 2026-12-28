module

public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.Topology.MetricSpace.Equicontinuity
import Mathlib.Topology.UniformSpace.Ascoli

/-!
# Uniform convergence of continuous representatives on a compact closure

At each point of the closure, an error bounded away from zero persists on a
neighborhood of positive restricted measure if there is a common modulus.
Convergence in measure rules this out. Equicontinuity then gives uniform
convergence on the compact closure.
-/

public section

namespace SpontaneousStochasticity.ViscProc

open Filter MeasureTheory Set
open scoped Topology

/-- On the compact closure of an open set, equicontinuous representatives that
converge in measure to a continuous representative converge uniformly. -/
theorem viscProc_tendstoUniformlyOn_of_tendstoInMeasure
    {ι X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    {l : Filter ι} {μ : Measure X} [μ.IsOpenPosMeasure]
    {Q : Set X} (hQ : IsOpen Q) (hc : IsCompact (closure Q))
    {f : ι → X → ℝ} {g : X → ℝ}
    (hEQ : Equicontinuous (fun i (x : closure Q) => f i x))
    (hg : ContinuousOn g (closure Q))
    (hfg : TendstoInMeasure (μ.restrict Q) f l g) :
    TendstoUniformlyOn f g l (closure Q) := by
  let : CompactSpace (closure Q) := isCompact_iff_compactSpace.mp hc
  apply tendstoUniformlyOn_iff_restrict.2
  apply (UniformFun.tendsto_iff_tendstoUniformly
    (F := fun i => UniformFun.ofFun (fun x : closure Q => f i x))
    (f := UniformFun.ofFun (fun x : closure Q => g x))).mp
  apply (hEQ.tendsto_uniformFun_iff_pi l (fun x : closure Q => g x)).2
  apply tendsto_pi_nhds.2
  intro x
  apply Metric.tendsto_nhds.2
  intro ε hε
  have hε3 : 0 < ε / 3 := div_pos hε (by norm_num)
  obtain ⟨δf, hδf, hf⟩ := Metric.equicontinuousAt_iff.mp (hEQ x) (ε / 3) hε3
  have hg' := (continuousOn_iff_continuous_domRestrict.mp hg).continuousAt (x := x)
  obtain ⟨δg, hδg, hgδ⟩ := Metric.continuousAt_iff.mp hg' (ε / 3) hε3
  let δ := min δf δg
  have hδ : 0 < δ := lt_min hδf hδg
  let U := Metric.ball (x : X) δ ∩ Q
  have hU_nonempty : U.Nonempty := by
    obtain ⟨y, hyQ, hy⟩ := Metric.mem_closure_iff.mp x.property δ hδ
    exact ⟨y, Metric.mem_ball.mpr ((dist_comm y (x : X)).symm ▸ hy), hyQ⟩
  have hU : 0 < (μ.restrict Q) U := by
    rw [Measure.restrict_apply (Metric.isOpen_ball.inter hQ).measurableSet,
      inter_eq_left.mpr inter_subset_right]
    exact (Metric.isOpen_ball.inter hQ).measure_pos μ hU_nonempty
  have ht := tendstoInMeasure_iff_dist.mp hfg (ε / 3) hε3
  filter_upwards [ht.eventually (gt_mem_nhds hU)] with i hi
  by_contra! hbad
  apply (not_le_of_gt hi)
  apply measure_mono
  intro y hy
  let y' : closure Q := ⟨y, subset_closure hy.2⟩
  have hyd : dist y' x < δ := hy.1
  have hfy := hf y' (hyd.trans_le (min_le_left _ _)) i
  have hgy := hgδ (hyd.trans_le (min_le_right _ _))
  rw [dist_comm] at hfy
  change dist (f i y) (f i x) < ε / 3 at hfy
  change dist (g y) (g x) < ε / 3 at hgy
  change ε / 3 ≤ dist (f i y) (g y)
  have htri := (dist_triangle (f i x) (f i y) (g x)).trans
    (add_le_add_right (dist_triangle (f i y) (g y) (g x)) _)
  rw [dist_comm (f i x) (f i y)] at htri
  linarith only [hbad, hfy, hgy, htri]

end SpontaneousStochasticity.ViscProc
