module

public import Algsuperdiff.Section4.Support.AffineExcess
public import Mathlib.Analysis.InnerProductSpace.Harmonic.Basic
public import Algsuperdiff.Section4.Provider.ExcessDecay.OneStepSchauderBridge
import Algsuperdiff.Section4.Provider.ExcessDecay.OneStepSchauderProducer
import Algsuperdiff.Section4.Provider.ExcessDecay.CaccioppoliInteriorGeometry
import Algsuperdiff.Section4.Provider.Schauder.CubeSchauderOneStep

/-!
# Exact one-power affine excess decay for harmonic functions

On the interior concentric cube, the gradient is Lipschitz with its
Lipschitz constant controlled by the outer affine error. The affine
Taylor competitor then gives one full power of the scale ratio.
-/

public section

namespace SpontaneousStochasticity.Affine

open Homogenization Homogenization.Book MeasureTheory InnerProductSpace
open Algsuperdiff.Section4.Support Algsuperdiff.Section4.Provider.ExcessDecay
open Algsuperdiff.Section4.Provider.ExcessDecay.Schauder
open Algsuperdiff.Section4.Provider.Schauder

variable {d : ℕ}

private theorem truncated_zero_eq_centered {k m : ℤ} (h : k ≤ m) :
    truncatedWindow (0 : Vec d) m k = openCubeSet (originCube d k) := by
  rw [truncatedWindow]
  simp only [zero_add, Set.image_id', Set.inter_eq_left]
  exact openCubeSet_originCube_subset_of_le h

/-- On centered triadic cubes, harmonicity gives linear decay in the side
ratio for the affine excess. The outer cube has scale `j-1` and the target
cube has scale `j-b`, where `b ≥ 2`. -/
theorem exists_triadic_harmonic_excess_decay (d : ℕ) [NeZero d] :
    ∃ C : ℝ, 0 < C ∧ ∀ (j b : ℤ), 2 ≤ b → ∀ v : Vec d → ℝ,
      HarmonicOnNhd (v ∘ toEuc.symm)
        ((toEuc : Vec d → EuclideanSpace ℝ (Fin d)) '' openCubeSet (originCube d (j - 1))) →
      MemLp v 2 (volume.restrict (openCubeSet (originCube d (j - 1)))) →
      affineExcessScaled (j - b) (openCubeSet (originCube d (j - b))) v ≤
        C * (3 : ℝ) ^ (-b) * affineExcessScaled (j - 1) (openCubeSet (originCube d (j - 1))) v := by
  let C := (2 * (d : ℝ)) * (4 * schauderConst d) * schauderRatioConst d * 27
  have hC : 0 ≤ C := by
    exact mul_nonneg (mul_nonneg (mul_nonneg (by positivity)
      (mul_nonneg (by norm_num) (schauderConst_nonneg d))) (schauderRatioConst_nonneg d))
      (by norm_num)
  refine ⟨1 + C, by positivity, ?_⟩
  intro j b hb v hv hmem
  let W₂ := truncatedWindow (0 : Vec d) (j - 1) (j + 1 - 2)
  let W := truncatedWindow (0 : Vec d) (j - 1) (j + 1 - 3)
  let Z := truncatedWindow (0 : Vec d) (j - 1) (j - b)
  let R : ℝ := (3 : ℝ) ^ (j + 1 - 3) / 2
  let A := affineExcessRaw W₂ v
  let L := 4 * schauderConst d * R⁻¹ * R⁻¹ * (schauderRatioConst d * A)
  have hz : (0 : Vec d) ∈ openCubeSet (originCube d (j - 1)) :=
    zero_mem_openCubeSet_originCube d _
  have hW₂ : W₂ = openCubeSet (originCube d (j - 1)) := by
    change truncatedWindow (0 : Vec d) (j - 1) (j + 1 - 2) = _
    rw [show j + 1 - 2 = j - 1 by omega, truncated_zero_eq_centered le_rfl]
  have hZ : Z = openCubeSet (originCube d (j - b)) :=
    truncated_zero_eq_centered (by omega)
  have hZW : Z ⊆ W := truncatedWindow_mono _ _ (by omega)
  have hZW₂ : Z ⊆ W₂ := truncatedWindow_mono _ _ (by omega)
  have hWW₂ : W ⊆ W₂ := truncatedWindow_mono _ _ (by omega)
  have hcube : (fun y : Vec d => 0 + y) '' openCubeSet (originCube d (j + 1 - 2)) ⊆
      openCubeSet (originCube d (j - 1)) := by
    simp only [zero_add, Set.image_id', show j + 1 - 2 = j - 1 by omega, Set.Subset.rfl]
  have hR : 0 < R := half_pos (zpow_pos (by norm_num) _)
  have hL : 0 ≤ L := by
    exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num)
      (schauderConst_nonneg d)) (inv_nonneg.mpr hR.le)) (inv_nonneg.mpr hR.le))
      (mul_nonneg (schauderRatioConst_nonneg d) (affineExcessRaw_nonneg _ _))
  have hvW₂ : HarmonicOnNhd (v ∘ toEuc.symm)
      ((toEuc : Vec d → EuclideanSpace ℝ (Fin d)) '' W₂) := hW₂.symm ▸ hv
  have hmem₂ : MemLp v 2 (volume.restrict W₂) := hW₂.symm ▸ hmem
  have hLip := gradField_lipschitzOn_of_harmonic hvW₂
    (convex_truncatedWindow 0 (j - 1) (j + 1 - 3)) hR (schauderRatioConst_nonneg d)
    (fun p hp => metricBall_toEuc_subset_image_of_interior hcube hp)
    (fun p hp => euclideanBall_subset_truncatedWindow_of_interior hcube hp (half_pos hR)
      (half_le_self hR.le))
    (volume_toReal_truncatedWindow_pos 0 hz (by omega))
    (fun p _ => lt_of_le_of_ne ENNReal.toReal_nonneg
      (Ch01.volume_euclideanBall_toReal_ne_zero p (half_pos hR)).symm)
    (fun p _ => sqrt_volume_ratio_le hz (by omega) p)
    (fun c g => integrableOn_sub_affineEval_sq_truncatedWindow 0 hmem₂ c g)
  have hWS : ∀ p ∈ W, toEuc p ∈
      ((toEuc : Vec d → EuclideanSpace ℝ (Fin d)) '' W₂) :=
    fun p hp => ⟨p, hWW₂ hp, rfl⟩
  have hgrad := hasGradientOn_gradField hvW₂ hWS
  have hcont := continuousOn_gradField_coord hvW₂ hWS
  have hdiam : ∀ p ∈ W, ∀ q ∈ W, ‖p - q‖ ≤ (3 : ℝ) ^ (j + 1 - 3) :=
    fun p hp q hq => norm_sub_le_of_mem_truncatedWindow_pair hp hq
  have hHolder := holderHalf_of_lipschitzOn hL hLip hdiam
  have hint : ∀ i, IntegrableOn (fun p => gradField v p i) W :=
    fun i => integrableOn_gradField_coord
      (measurableSet_truncatedWindow 0 (j - 1) (j + 1 - 3))
      (volume_truncatedWindow_lt_top 0 (j - 1) (j + 1 - 3)).ne
      (mul_nonneg hL (Real.sqrt_nonneg _)) hcont hHolder hdiam
      (mem_truncatedWindow_self (j + 1 - 3) hz) i
  have hTaylor := affineExcessRaw_le_taylorLipschitz (k := j - b) hz (by omega) hL
    (hmem₂.mono_measure (Measure.restrict_mono hZW₂ le_rfl))
    (fun i => (hint i).mono_set hZW) (fun p hp => (hgrad p (hZW hp)).mono hZW)
    (fun p hp q hq => hLip p (hZW hp) q (hZW hq))
  have hpos : 0 ≤ (3 : ℝ) ^ (-(j - b)) := (zpow_pos (by norm_num) _).le
  have hscaled := mul_le_mul_of_nonneg_left hTaylor hpos
  rw [← hZ, affineExcessScaled]
  have hfactor :
      (3 : ℝ) ^ (-(j - b)) * (2 * (d : ℝ) * L * ((3 : ℝ) ^ (j - b) / 2) ^ 2) =
        C * (3 : ℝ) ^ (-b) * affineExcessScaled (j - 1)
          (openCubeSet (originCube d (j - 1))) v := by
    rw [affineExcessScaled, ← hW₂]
    change _ = C * (3 : ℝ) ^ (-b) * ((3 : ℝ) ^ (-(j - 1)) * A)
    have hpow (x : ℤ) : ((3 : ℝ) ^ x)⁻¹ = (3 : ℝ) ^ (-x) := (zpow_neg _ _).symm
    have hrinv : R⁻¹ = 2 * (3 : ℝ) ^ (-(j + 1 - 3)) := by
      change (((3 : ℝ) ^ (j + 1 - 3)) / 2)⁻¹ = _
      rw [inv_div, div_eq_mul_inv, hpow]
    have hsum : -(j - b) + (j - b) + (j - b) + -(j + 1 - 3) + -(j + 1 - 3)
        = -b + -(j - 1) + 3 := by omega
    have hthree : (3 : ℝ) ^ (3 : ℤ) = 27 := by norm_num
    calc
      _ = (2 * (d : ℝ)) * (4 * schauderConst d) * schauderRatioConst d * A *
          ((3 : ℝ) ^ (-(j - b)) * 3 ^ (j - b) * 3 ^ (j - b) *
            3 ^ (-(j + 1 - 3)) * 3 ^ (-(j + 1 - 3))) := by
        dsimp only [L]
        rw [hrinv]
        ring
      _ = _ := by
        rw [← zpow_add₀ (by norm_num : (3 : ℝ) ≠ 0), ← zpow_add₀ (by norm_num : (3 : ℝ) ≠ 0),
          ← zpow_add₀ (by norm_num : (3 : ℝ) ≠ 0), ← zpow_add₀ (by norm_num : (3 : ℝ) ≠ 0),
          hsum, zpow_add₀ (by norm_num : (3 : ℝ) ≠ 0), zpow_add₀ (by norm_num : (3 : ℝ) ≠ 0),
          hthree]
        dsimp only [C]
        ring
  rw [hfactor] at hscaled
  refine hscaled.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one)
      (zpow_pos (by norm_num) _).le) ?_)
  exact mul_nonneg (zpow_pos (by norm_num) _).le (affineExcessRaw_nonneg _ _)

end SpontaneousStochasticity.Affine
