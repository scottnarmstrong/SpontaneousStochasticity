module

public import SpontaneousStochasticity.Statements.Defs.AnchoredStream
public import SpontaneousStochasticity.Statements.Defs.OpenCube
import SpontaneousStochasticity.Classical.CubeGeometry
import SpontaneousStochasticity.Viscous.Data.Series

/-! # Stream oscillation on cubes

The norm in the oscillation is the Euclidean matrix operator norm, which
controls the coefficient in the weak energy inequality.
-/

public section

namespace SpontaneousStochasticity.Contain

open Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions
open scoped ENNReal

variable {d : ℕ}

/-- The supremum of the operator norms of all pairwise stream differences. -/
@[expose] noncomputable def streamOscillation (U : Set (Vec d)) (k : Vec d → Mat d) : ℝ≥0∞ :=
  ⨆ (x : U) (y : U), ENNReal.ofReal (matrixOperatorNorm (k x.1 - k y.1))

/-- Continuous streams have bounded pairwise differences on a cube. -/
private theorem streamOscillation_cube_bddAbove {k : Vec d → Mat d} (hk : Continuous k)
    (z : Vec d) {r : ℝ} (hr : 0 < r) :
    BddAbove {t : ℝ | ∃ x ∈ openCube z r, ∃ y ∈ openCube z r,
      t = matrixOperatorNorm (k x - k y)} := by
  let K := Metric.closedBall z (r / 2)
  let F : Vec d × Vec d → ℝ := fun p => matrixOperatorNorm (k p.1 - k p.2)
  have hK : IsCompact K := isCompact_closedBall _ _
  have hF : Continuous F :=
    ShellField.continuous_matrixOperatorNorm.comp
      ((hk.comp continuous_fst).sub (hk.comp continuous_snd))
  have hsub : openCube z r ⊆ K := by
    rw [Classical.openCube_eq_supBall z hr]
    exact Metric.ball_subset_closedBall
  refine ((hK.prod hK).image hF).bddAbove.mono ?_
  rintro t ⟨x, hx, y, hy, rfl⟩
  exact ⟨(x, y), ⟨hsub hx, hsub hy⟩, rfl⟩

/-- The oscillation of a continuous stream is finite on a bounded cube. -/
theorem streamOscillation_cube_ne_top {k : Vec d → Mat d} (hk : Continuous k)
    (z : Vec d) {r : ℝ} (hr : 0 < r) :
    streamOscillation (openCube z r) k ≠ ∞ := by
  obtain ⟨B, hB⟩ := streamOscillation_cube_bddAbove hk z hr
  apply ne_top_of_le_ne_top ENNReal.ofReal_ne_top
  unfold streamOscillation
  exact iSup_le fun x => iSup_le fun y => ENNReal.ofReal_le_ofReal (hB ⟨x, x.2, y, y.2, rfl⟩)

/-- Each pair of points in a cube is controlled by its real oscillation. -/
theorem matrixOperatorNorm_sub_le_streamOscillation_cube {k : Vec d → Mat d}
    (hk : Continuous k) {z : Vec d} {r : ℝ} (hr : 0 < r) {x y : Vec d}
    (hx : x ∈ openCube z r) (hy : y ∈ openCube z r) :
    matrixOperatorNorm (k x - k y) ≤ (streamOscillation (openCube z r) k).toReal := by
  have h : ENNReal.ofReal (matrixOperatorNorm (k x - k y)) ≤
      streamOscillation (openCube z r) k :=
    le_iSup_of_le ⟨x, hx⟩ (le_iSup_of_le ⟨y, hy⟩ le_rfl)
  simpa only [ENNReal.toReal_ofReal (matrixOperatorNorm_nonneg _)] using
    ENNReal.toReal_mono (streamOscillation_cube_ne_top hk z hr) h

/-- The oscillation bounds the anchored stream after subtraction at the cube center. -/
theorem matrixOperatorNorm_anchoredStream_sub_center_le {gamma : ℝ}
    (hgamma : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32) (j : OmegaReg d gamma)
    {z : Vec d} {r : ℝ} (hr : 0 < r) {x : Vec d} (hx : x ∈ openCube z r) :
    matrixOperatorNorm (anchoredStream hgamma j x - anchoredStream hgamma j z) ≤
      (streamOscillation (openCube z r) (anchoredStream hgamma j)).toReal := by
  apply matrixOperatorNorm_sub_le_streamOscillation_cube
    (Viscous.anchoredStream_continuous hgamma j) hr hx
  rw [Classical.openCube_eq_supBall z hr]
  exact Metric.mem_ball_self (half_pos hr)

end SpontaneousStochasticity.Contain
