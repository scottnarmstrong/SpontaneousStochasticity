module

public import SpontaneousStochasticity.Statements.Defs.OpenCube
public import Homogenization.Geometry.CubeMeasure
public import Homogenization.Geometry.TriadicCubeTranslation
public import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.MetricSpace.Pseudo.Pi

/-! # Triadic meshes of the unit cube in Appendix A -/

public section

namespace SpontaneousStochasticity.Ergodic

open Filter Homogenization MeasureTheory
open scoped Topology

variable {d : ℕ}

theorem triadic_openCubeSet_eq_openCube (Q : TriadicCube d) :
    openCubeSet Q = openCube (triadicCubeShift Q) (cubeScaleFactor Q) := by
  ext x
  simp only [openCubeSet, openCube, Set.mem_pi, Set.mem_univ, Set.mem_Ioo, true_implies,
    Set.mem_ofPred_eq, triadicCubeShift]
  apply forall_congr'
  intro i
  have hlo : ((Q.index i : ℝ) - 1 / 2) * cubeScaleFactor Q =
      (Q.index i : ℝ) * cubeScaleFactor Q - cubeScaleFactor Q / 2 := by ring
  have hhi : ((Q.index i : ℝ) + 1 / 2) * cubeScaleFactor Q =
      (Q.index i : ℝ) * cubeScaleFactor Q + cubeScaleFactor Q / 2 := by ring
  rw [hlo, hhi]

theorem triadic_openUnitCube_eq (d : ℕ) :
    openCubeSet (originCube d 0) = openCube (0 : Vec d) 1 := by
  rw [triadic_openCubeSet_eq_openCube, cubeScaleFactor_originCube, zpow_zero]
  congr 1
  funext i
  simp [triadicCubeShift, originCube]

private theorem triadic_dist_center_le (Q : TriadicCube d) {x : Vec d} (hx : x ∈ cubeSet Q) :
    dist x (triadicCubeShift Q) ≤ cubeScaleFactor Q / 2 := by
  have hp : 0 < cubeScaleFactor Q := zpow_pos (by norm_num) _
  rw [dist_pi_le_iff (by positivity)]
  intro i
  rw [Real.dist_eq, abs_le]
  have h := hx i
  change (((Q.index i : ℝ) - 1 / 2) * cubeScaleFactor Q ≤ x i) ∧
    (x i < ((Q.index i : ℝ) + 1 / 2) * cubeScaleFactor Q) at h
  simp only [triadicCubeShift]
  constructor
  · linarith only [h.1]
  · linarith only [h.2]

private theorem mesh_scale (n : ℕ) {Q : TriadicCube d}
    (hQ : Q ∈ descendantsAtDepth (originCube d 0) n) :
    cubeScaleFactor Q = (1 / 3 : ℝ) ^ n := by
  rw [cubeScaleFactor, scale_eq_sub_of_mem_descendantsAtDepth hQ]
  change (3 : ℝ) ^ (0 - (n : ℤ)) = _
  rw [zero_sub, zpow_neg, zpow_natCast, one_div, inv_pow]

/-- At sufficiently small fixed mesh, center values approximate the weight
uniformly on the cells, including their half-open boundary representatives. -/
theorem exists_triadic_mesh_approximation {w : Vec d → ℝ} (hw : UniformContinuous w)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ n : ℕ, ∀ Q ∈ descendantsAtDepth (originCube d 0) n, ∀ x ∈ cubeSet Q,
      |w x - w (triadicCubeShift Q)| < ε := by
  obtain ⟨δ, hδ, hmod⟩ := Metric.uniformContinuous_iff.mp hw ε hε
  have hscale := tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 3 : ℝ))
    (by norm_num) (by norm_num)
  obtain ⟨n, hn⟩ := (hscale.eventually (gt_mem_nhds hδ)).exists
  refine ⟨n, fun Q hQ x hx => ?_⟩
  rw [← Real.dist_eq]
  apply hmod
  exact (triadic_dist_center_le Q hx).trans_lt (by rw [mesh_scale n hQ]; linarith)

/-- The countable set of triadic-cell assertions can be imposed on the same
event as the absolute-average assertion on the unit cube. -/
theorem ae_triadic_cell_limits {Ω E : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [TopologicalSpace E] {G : TriadicCube d → Ω → ℝ → E}
    {c : TriadicCube d → E} {M : Ω → Prop}
    (hM : ∀ᵐ ω ∂μ, M ω)
    (hcell : ∀ Q : TriadicCube d, ∀ᵐ ω ∂μ, Tendsto (G Q ω) atTop (𝓝 (c Q))) :
    ∀ᵐ ω ∂μ, M ω ∧ ∀ Q : TriadicCube d, Tendsto (G Q ω) atTop (𝓝 (c Q)) :=
  hM.and (ae_all_iff.2 hcell)

end SpontaneousStochasticity.Ergodic
