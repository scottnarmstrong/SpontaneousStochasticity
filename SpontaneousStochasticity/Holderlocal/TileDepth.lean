module

public import SpontaneousStochasticity.CutoffRegularity.LocalDepth
public import SpontaneousStochasticity.CutoffRegularity.LiteralDepth
public import Homogenization.Geometry.CubeMetric
import SpontaneousStochasticity.Depth.Measurable
import SpontaneousStochasticity.Classical.CubeGeometry
import Homogenization.Geometry.TriadicPartition

/-! # The finite collection of parent depths in the local bound -/

public section

namespace SpontaneousStochasticity.Holderlocal

open Homogenization MeasureTheory CutoffRegularity
open scoped ENNReal

variable {d : ℕ} {gamma cstar : ℝ} {P : ProbabilityMeasure (ShellSequence d)}

/-- The tiles of the scale-`m+1` cube, in its centered coordinates. -/
abbrev HolderTiles (d : ℕ) (m : ℤ) := ↥(descendantsAtDepth (originCube d (m + 1)) 2)

/-- The tile center after restoring the translation of the containing cube. -/
@[expose] noncomputable def holderTileCenter (z : Vec d) {m : ℤ} (k : HolderTiles d m) :
    Vec d := z + cubeCenter k.1

theorem holderTiles_card (d : ℕ) (m : ℤ) :
    Fintype.card (HolderTiles d m) = 3 ^ (2 * d) := by
  rw [Fintype.card_coe, descendantsAtDepth_card, ← pow_mul, Nat.mul_comm]

theorem holderTile_scale {m : ℤ} (k : HolderTiles d m) : k.1.scale = m - 1 := by
  have h := scale_eq_sub_of_mem_descendantsAtDepth k.2
  change k.1.scale = m + 1 - (2 : ℕ) at h
  omega

/-- Each depth test is on a parent inside the larger scale-`m+2` window. -/
theorem holderTile_parent_subset (z : Vec d) {m : ℤ} (k : HolderTiles d m) :
    openCube (holderTileCenter z k) ((3 : ℝ) ^ m) ⊆ openCube z ((3 : ℝ) ^ (m + 2)) := by
  have hpos : (0 : ℝ) < (3 : ℝ) ^ m := by positivity
  have hcenter : cubeCenter k.1 ∈ openCubeSet (originCube d (m + 1)) :=
    openCubeSet_subset_of_mem_descendantsAtDepth k.2 (by
      rw [← ball_cubeCenter_eq_openCubeSet]
      exact Metric.mem_ball_self (cubeRadius_pos _))
  have hc : dist (cubeCenter k.1) (0 : Vec d) < (3 : ℝ) ^ (m + 1) / 2 := by
    have hzero : cubeCenter (originCube d (m + 1)) = 0 := by
      ext i
      change (((0 : ℤ) : ℝ) * _) = 0
      simp
    rw [← ball_cubeCenter_eq_openCubeSet, hzero, cubeRadius,
      cubeScaleFactor_originCube, Metric.mem_ball] at hcenter
    simpa only [one_div, inv_mul_eq_div, mul_comm] using hcenter
  rw [Classical.openCube_eq_supBall _ hpos, Classical.openCube_eq_supBall _ (by positivity)]
  intro x hx
  have hxz := dist_triangle x (holderTileCenter z k) z
  have hc' : dist (holderTileCenter z k) z = dist (cubeCenter k.1) 0 := by
    rw [holderTileCenter, dist_eq_norm, dist_zero_right, add_sub_cancel_left]
  rw [Metric.mem_ball] at hx ⊢
  rw [hc'] at hxz
  rw [zpow_add₀ (by norm_num : (3 : ℝ) ≠ 0), zpow_one] at hc
  rw [zpow_add₀ (by norm_num : (3 : ℝ) ≠ 0)]
  norm_num
  linarith only [hxz, hx, hc, hpos]

/-- The factor `maxₖ 3^(β Nₖ)`, with infinite depth contributing infinity. -/
@[expose] noncomputable def holderTileDepthFactor (hP : ShellLaw d gamma cstar P)
    (nu : {v : ℝ // 0 < v}) (Creg : ℝ) (m : ℤ) (z : Vec d) (ω : ShellSequence d) : ℝ≥0∞ :=
  let β := Creg * Real.sqrt gamma
  ⨆ k : HolderTiles d m,
    let N := localCutoffDepth hP nu (1 - β) Creg m m (holderTileCenter z k) ω
    if N = ⊤ then ⊤ else ENNReal.ofReal ((3 : ℝ) ^ (β * (N.toNat : ℝ)))

/-- The maximum uses only the lower shells in the larger window. -/
theorem measurable_holderTileDepthFactor [NeZero d] (hP : ShellLaw d gamma cstar P)
    (nu : {v : ℝ // 0 < v}) {Creg : ℝ} (hC : 0 ≤ Creg)
    (hβ : Creg * Real.sqrt gamma < 1) (m : ℤ) (z : Vec d) :
    @Measurable (ShellSequence d) ℝ≥0∞ (Shell.lowerSigma m (openCube z ((3 : ℝ) ^ (m + 2)))) _
      (holderTileDepthFactor hP nu Creg m z) := by
  let β := Creg * Real.sqrt gamma
  let J := Shell.lowerSigma m (openCube z ((3 : ℝ) ^ (m + 2)))
  let : MeasurableSpace (ShellSequence d) := J
  apply Measurable.iSup
  intro k
  let F : ℕ∞ → ℝ≥0∞ := fun N =>
    if N = ⊤ then ⊤ else ENNReal.ofReal ((3 : ℝ) ^ (β * (N.toNat : ℝ)))
  have hN := Depth.measurable_localCutoffDepth hP nu (sub_pos.mpr hβ)
    (sub_le_self 1 (mul_nonneg hC (Real.sqrt_nonneg _))) hC m m (holderTileCenter z k)
  exact (Measurable.of_discrete (f := F)).comp
    (hN.mono (Shell.restrictionSigma_mono le_rfl (holderTile_parent_subset z k)) le_rfl)

end SpontaneousStochasticity.Holderlocal
