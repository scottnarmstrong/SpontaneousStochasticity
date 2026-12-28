module

public import SpontaneousStochasticity.Composite.BlockTileSensitivity
public import SpontaneousStochasticity.Blocks.FieldClass
import Algsuperdiff.Section4.Provider.Annular.ValueBridge
import Algsuperdiff.Section3.Provider.Localization.AdjointInjection
import SpontaneousStochasticity.Classical.CubeGeometry
import SpontaneousStochasticity.ZeroTraceNegativeNorm.CubeTransport
import Homogenization.Geometry.TriadicCubeTranslation
import Algsuperdiff.Section3.Provider.Stream.IncrementLinfty

/-! # Rescaling the value and derivative sizes of a block perturbation -/

public section

namespace SpontaneousStochasticity.Composite

open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3 Algsuperdiff.Frozen.Section24
open Algsuperdiff.Section3.Provider.BadEvents Algsuperdiff.Section3.Provider.Stream
open Homogenization Homogenization.Book.Ch02 MeasureTheory
open SpontaneousStochasticity.Blocks
open scoped Matrix.Norms.Elementwise

/-- The coefficient cube is the open cube at the same center and side length. -/
theorem composite_openCubeSet_eq {d : ℕ} (Q : TriadicCube d) :
    openCubeSet Q = openCube (cubeBasePoint Q) ((3 : ℝ) ^ Q.scale) := by
  exact (ZeroTraceNegativeNorm.openCube_eq_openCubeSet_triadic Q).symm

private theorem block_cube_axis_map {d : ℕ} (Q : TriadicCube d) {x : Vec d}
    (hx : x ∈ openCubeSet (originCube d 0)) :
    ((3 : ℝ) ^ Q.scale) • x + cubeBasePoint Q ∈ openCubeSet Q := by
  rw [openCubeSet_eq_translateSet_smul_originCube_zero Q]
  exact ⟨_, ⟨x, hx, rfl⟩, rfl⟩

private theorem cubeSup_bdd {d : ℕ} (Q : TriadicCube d) {f : Vec d → ℝ} (hf : Continuous f) :
    BddAbove (Set.range fun x : openCubeSet Q => f x.1) := by
  have hc : IsCompact (closure (openCubeSet Q)) := by
    rw [composite_openCubeSet_eq, Classical.closure_openCube_eq_supClosedBall _ (by positivity)]
    exact isCompact_closedBall _ _
  refine (hc.image hf).bddAbove.mono ?_
  rintro _ ⟨x, rfl⟩
  exact ⟨x.1, subset_closure x.2, rfl⟩

/-- The normalized perturbation value gauge on a subcube is bounded by the
supremum of the same normalized perturbation on its containing tile. -/
theorem composite_block_valueGauge_le {d : ℕ} (U W : TriadicCube d)
    (hUW : openCubeSet U ⊆ openCubeSet W) (f : ShellField d) (σ : {v : ℝ // 0 < v}) :
    σ.1⁻¹ * (cubeUnitCube U f).valueL2 ≤
      skewSupNorm (openCubeSet W) (fun x => σ.1⁻¹ • f x) := by
  let K : ℝ := skewSupNorm (openCubeSet W) (fun x => σ.1⁻¹ • f x)
  have hK : 0 ≤ K := Real.iSup_nonneg fun _ => matrixOperatorNorm_nonneg _
  have hc : Continuous (fun x : Vec d => σ.1⁻¹ • f x) := f.1.1.continuous.const_smul (σ.1⁻¹)
  have hc' : Continuous (fun x : Vec d => matrixOperatorNorm (σ.1⁻¹ • f x)) :=
    ShellField.continuous_matrixOperatorNorm.comp hc
  have hb := cubeSup_bdd W hc'
  have hL : (cubeUnitCube U f).valueL2 ≤ σ.1 * K := by
    apply Algsuperdiff.Section4.Provider.Annular.valueL2_le_of_ae_bound _ (mul_nonneg σ.2.le hK)
    filter_upwards [ae_restrict_mem (measurableSet_openCubeSet (originCube d 0))] with x hx
    let y := (3 : ℝ) ^ U.scale • x + cubeBasePoint U
    have hy : y ∈ openCubeSet W := hUW (block_cube_axis_map U hx)
    have h := le_ciSup hb (⟨y, hy⟩ : openCubeSet W)
    change matrixOperatorNorm (σ.1⁻¹ • f y) ≤ K at h
    rw [matrixOperatorNorm_smul_real, abs_of_nonneg (inv_nonneg.mpr σ.2.le)] at h
    rw [cubeUnitCube_value, matrixNorm_eq_matrixOperatorNorm]
    exact (inv_mul_le_iff₀ σ.2).mp h
  exact (inv_mul_le_iff₀ σ.2).mpr hL

private theorem block_derivative_sup_nonneg {d : ℕ} (Q : TriadicCube d) (g : ShellField d) :
    0 ≤ (⨆ x : openCubeSet Q, ShellField.matrixDerivativeNorm (g.deriv x.1)) ∧
    0 ≤ (⨆ x : openCubeSet Q, ShellField.matrixSecondDerivativeNorm (g.secondDeriv x.1)) :=
  ⟨Real.iSup_nonneg fun _ => ShellField.matrixDerivativeNorm_nonneg _,
    Real.iSup_nonneg fun _ => ShellField.matrixSecondDerivativeNorm_nonneg _⟩

private theorem block_derivative_size_on_cube {d : ℕ} (Q : TriadicCube d) (g : ShellField d) :
    blockDerivativeSize Q.scale (cubeBasePoint Q) g =
      (3 : ℝ) ^ Q.scale * (⨆ x : openCubeSet Q, ShellField.matrixDerivativeNorm (g.deriv x.1)) +
      (3 : ℝ) ^ (2 * Q.scale) *
        (⨆ x : openCubeSet Q, ShellField.matrixSecondDerivativeNorm (g.secondDeriv x.1)) := by
  have hD : fderiv ℝ g = g.deriv := funext fun x => (g.hasFDerivAt x).fderiv
  have hH : fderiv ℝ g.deriv = g.secondDeriv := funext fun x => (g.deriv_hasFDerivAt x).fderiv
  rw [blockDerivativeSize, ← composite_openCubeSet_eq Q]
  have he₁ := congrArg (fun F : Vec d → ShellField.MatrixDerivative d =>
     ⨆ x : openCubeSet Q, ShellField.matrixDerivativeNorm (F x.1)) hD
  have hHD : fderiv ℝ (fderiv ℝ g) = g.secondDeriv := by rw [hD]; exact hH
  have he₂ := congrArg (fun F : Vec d → ShellField.MatrixSecondDerivative d =>
    ⨆ x : openCubeSet Q, ShellField.matrixSecondDerivativeNorm (F x.1)) hHD
  exact congrArg₂ (· + ·) (congrArg ((3 : ℝ) ^ Q.scale * ·) he₁)
    (congrArg ((3 : ℝ) ^ (2 * Q.scale) * ·) he₂)

/-- The rescaled oscillation gauge is controlled by the sum of the two
scaled derivative suprema of the normalized perturbation. -/
theorem composite_block_oscGauge_le {d : ℕ} (Q : TriadicCube d) (f : ShellField d)
    (σ : {v : ℝ // 0 < v}) :
    σ.1⁻¹ * cubeOscGauge Q f ≤
      blockDerivativeSize Q.scale (cubeBasePoint Q) (ShellField.scale σ.1⁻¹ f) := by
  let g := ShellField.scale σ.1⁻¹ f
  let ρ := (3 : ℝ) ^ Q.scale
  let f' := ShellField.spatialScale ρ (ShellField.translate (cubeBasePoint Q) f)
  let D := ⨆ x : openCubeSet Q, ShellField.matrixDerivativeNorm (g.deriv x.1)
  let H := ⨆ x : openCubeSet Q, ShellField.matrixSecondDerivativeNorm (g.secondDeriv x.1)
  obtain ⟨hD, hH⟩ := block_derivative_sup_nonneg Q g
  have hρ : 0 < ρ := zpow_pos (by norm_num) _
  have hD₁ : ShellField.unitCubeDerivNorm f' ≤ σ.1 * (ρ * D) := by
    unfold ShellField.unitCubeDerivNorm
    apply csSup_le (Set.range_nonempty _)
    rintro _ ⟨_ | x, rfl⟩
    · exact mul_nonneg σ.2.le (mul_nonneg hρ.le hD)
    · let y := ρ • x.1 + cubeBasePoint Q
      have hy : y ∈ openCubeSet Q := block_cube_axis_map Q x.2
      have h := le_ciSup (cubeSup_bdd Q (ShellField.matrixDerivativeNorm_continuous.comp g.deriv.continuous))
        (⟨y, hy⟩ : openCubeSet Q)
      change ShellField.matrixDerivativeNorm (g.deriv y) ≤ D at h
      dsimp only [g] at h
      rw [ShellField.scale_deriv, matrixDerivativeNorm_smul_of_nonneg (inv_nonneg.mpr σ.2.le)] at h
      change ShellField.matrixDerivativeNorm (f'.deriv x.1) ≤ _
      dsimp only [f']
      rw [ShellField.spatialScale_deriv, ShellField.translate_deriv,
        matrixDerivativeNorm_smul_of_nonneg hρ.le, mul_left_comm σ.1]
      exact mul_le_mul_of_nonneg_left ((inv_mul_le_iff₀ σ.2).mp h) hρ.le
  have hH₁ : ShellField.unitCubeSecondDerivNorm f' ≤ σ.1 * (ρ ^ 2 * H) := by
    refine (ShellField.unitCubeSecondDerivNorm_le_iff f' _).2
      ⟨mul_nonneg σ.2.le (mul_nonneg (sq_nonneg _) hH), fun x => ?_⟩
    let y := ρ • x.1 + cubeBasePoint Q
    have hy : y ∈ openCubeSet Q := block_cube_axis_map Q x.2
    have h := le_ciSup
      (cubeSup_bdd Q (ShellField.matrixSecondDerivativeNorm_continuous.comp g.secondDeriv.continuous))
      (⟨y, hy⟩ : openCubeSet Q)
    change ShellField.matrixSecondDerivativeNorm (g.secondDeriv y) ≤ H at h
    dsimp only [g] at h
    rw [ShellField.scale_secondDeriv,
      matrixSecondDerivativeNorm_smul_of_nonneg (inv_nonneg.mpr σ.2.le)] at h
    dsimp only [f']
    rw [ShellField.spatialScale_secondDeriv, ShellField.translate_secondDeriv,
      matrixSecondDerivativeNorm_smul_of_nonneg (sq_nonneg ρ), mul_left_comm σ.1]
    exact mul_le_mul_of_nonneg_left ((inv_mul_le_iff₀ σ.2).mp h) (sq_nonneg _)
  have he : (3 : ℝ) ^ (2 * Q.scale) = ρ ^ 2 := by
    rw [two_mul, zpow_add₀ (by norm_num : (3 : ℝ) ≠ 0), sq]
  rw [← max_unitCubeDerivNorm_cube, block_derivative_size_on_cube, he]
  change σ.1⁻¹ * max (ShellField.unitCubeSecondDerivNorm f') (ShellField.unitCubeDerivNorm f') ≤
    ρ * D + ρ ^ 2 * H
  apply (inv_mul_le_iff₀ σ.2).mpr
  rw [mul_add]
  exact max_le (hH₁.trans (le_add_of_nonneg_left (mul_nonneg σ.2.le (mul_nonneg hρ.le hD))))
    (hD₁.trans (le_add_of_nonneg_right (mul_nonneg σ.2.le (mul_nonneg (sq_nonneg _) hH))))

/-- Scaled derivative sizes of shell fields are nonnegative. -/
theorem composite_blockDerivativeSize_nonneg {d : ℕ} (Q : TriadicCube d) (g : ShellField d) :
    0 ≤ blockDerivativeSize Q.scale (cubeBasePoint Q) g := by
  obtain ⟨h₁, h₂⟩ := block_derivative_sup_nonneg Q g
  rw [block_derivative_size_on_cube]
  exact add_nonneg (mul_nonneg (by positivity) h₁) (mul_nonneg (by positivity) h₂)

/-- Reversing the skew field does not change its scaled derivative size. -/
theorem composite_blockDerivativeSize_negate {d : ℕ} (Q : TriadicCube d) (g : ShellField d) :
    blockDerivativeSize Q.scale (cubeBasePoint Q) (ShellField.negate g) =
      blockDerivativeSize Q.scale (cubeBasePoint Q) g := by
  rw [block_derivative_size_on_cube, block_derivative_size_on_cube]
  simp only [ShellField.negate_deriv, ShellField.negate_secondDeriv,
    ShellField.matrixDerivativeNorm_neg, Algsuperdiff.Section3.Provider.Localization.matrixSecondDerivativeNorm_neg]

/-- Reversing the skew field does not change its value supremum. -/
theorem composite_skewSupNorm_negate {d : ℕ} (U : Set (Vec d)) (g : ShellField d) :
    skewSupNorm U (ShellField.negate g) = skewSupNorm U g := by
  unfold skewSupNorm
  have he (x : U) : matrixOperatorNorm (ShellField.negate g x.1) = matrixOperatorNorm (g x.1) := by
    rw [ShellField.negate_apply, ← neg_one_smul ℝ, matrixOperatorNorm_smul_real]
    norm_num
  simp only [he]

/-- Passing to a descendant gains at least its relative side length in
the scaled derivative size of the perturbation. -/
theorem composite_blockDerivativeSize_descendant {d : ℕ} (W U : TriadicCube d) (j : ℕ)
    (hU : U ∈ descendantsAtScale W (W.scale - (j : ℤ))) (g : ShellField d) :
    blockDerivativeSize U.scale (cubeBasePoint U) g ≤
      (3 : ℝ) ^ (-(j : ℤ)) * blockDerivativeSize W.scale (cubeBasePoint W) g := by
  have hscale : U.scale = W.scale - (j : ℤ) := descendant_scale_eq_of_mem_descendantsAtScale hU
  have hUW := openCubeSet_subset_of_mem_descendantsAtScale
    (sub_le_self W.scale (Int.natCast_nonneg j)) hU
  let : Nonempty (openCubeSet U) := (openCubeSet_nonempty U).to_subtype
  have hs₁ : (⨆ x : openCubeSet U, ShellField.matrixDerivativeNorm (g.deriv x.1)) ≤
      ⨆ x : openCubeSet W, ShellField.matrixDerivativeNorm (g.deriv x.1) := by
    apply ciSup_le
    intro x
    exact le_ciSup (cubeSup_bdd W (ShellField.matrixDerivativeNorm_continuous.comp g.deriv.continuous))
      (⟨x.1, hUW x.2⟩ : openCubeSet W)
  have hs₂ : (⨆ x : openCubeSet U, ShellField.matrixSecondDerivativeNorm (g.secondDeriv x.1)) ≤
      ⨆ x : openCubeSet W, ShellField.matrixSecondDerivativeNorm (g.secondDeriv x.1) := by
    apply ciSup_le
    intro x
    exact le_ciSup (cubeSup_bdd W (ShellField.matrixSecondDerivativeNorm_continuous.comp g.secondDeriv.continuous))
      (⟨x.1, hUW x.2⟩ : openCubeSet W)
  have h3 : (0 : ℝ) < 3 := by norm_num
  have hz₁ : (3 : ℝ) ^ U.scale = 3 ^ (-(j : ℤ)) * 3 ^ W.scale := by
    rw [hscale, sub_eq_neg_add, zpow_add₀ h3.ne']
  have hz₂ : (3 : ℝ) ^ (2 * U.scale) ≤ 3 ^ (-(j : ℤ)) * 3 ^ (2 * W.scale) := by
    rw [← zpow_add₀ h3.ne']
    exact zpow_le_zpow_right₀ (by norm_num) (by omega)
  rw [block_derivative_size_on_cube, block_derivative_size_on_cube, mul_add, ← mul_assoc, ← mul_assoc]
  exact add_le_add (by rw [← hz₁]; exact mul_le_mul_of_nonneg_left hs₁ (zpow_nonneg h3.le _))
    (mul_le_mul hz₂ hs₂ (block_derivative_sup_nonneg U g).2 (by positivity))

end SpontaneousStochasticity.Composite
