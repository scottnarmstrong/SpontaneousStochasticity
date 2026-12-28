module

public import SpontaneousStochasticity.Statements.Defs.OpenCube
public import Homogenization.Ambient.CoefficientFieldHilbert
public import Homogenization.Sobolev.WeakDerivatives
import SpontaneousStochasticity.Contain.CubeCutoff
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-! # Bounded smooth cutoffs between concentric cubes -/

public section

namespace SpontaneousStochasticity.UniformRates.LevelEnergy

open Homogenization Set
open scoped NNReal Real

variable {d : ℕ}

/-- A sine composition bounds the absolute value by one while preserving
both plateaus and the reciprocal dependence on the gap between the cubes. -/
theorem exists_cutoff (x : Vec d) {r R : ℝ} (hr : 0 < r) (hrR : r < R) :
    ∃ η : Vec d → ℝ, ContDiff ℝ (⊤ : ℕ∞) η ∧ HasCompactSupport η ∧
      tsupport η ⊆ openCube x R ∧ (∀ y ∈ openCube x r, η y = 1) ∧
      (∀ y, |η y| ≤ 1) ∧
      ∀ y, ‖HilbertVec.ofVec (fun i => fderiv ℝ η y (basisVec i))‖ ≤
        (2 * π) * (R - r)⁻¹ := by
  have hgap := sub_pos.mpr hrR
  let K : ℝ≥0 := ⟨4 * (R - r)⁻¹, by positivity⟩
  have hK : 1 < (K : ℝ) * ((R - r) / 2) := by
    change 1 < 4 * (R - r)⁻¹ * ((R - r) / 2)
    field_simp
    norm_num
  obtain ⟨φ, hφ, hc, hs, ho, hg⟩ := Contain.containment_exists_sharp_cube_cutoff x hr hK
  let η (y : Vec d) := Real.sin (π / 2 * φ y)
  have hsub : tsupport η ⊆ tsupport φ := by
    apply closure_mono
    exact fun y hy h => hy (by simp [η, h])
  have hd : ContDiff ℝ (⊤ : ℕ∞) (fun y => π / 2 * φ y) := contDiff_const.mul hφ
  refine ⟨η, hd.sin, hc.of_isClosed_subset isClosed_closure hsub, hsub.trans hs,
    fun y hy => by simp [η, ho y hy], fun y => Real.abs_sin_le_one _, ?_⟩
  intro y
  let a := Real.cos (π / 2 * φ y)
  let p : Vec d := fun i => fderiv ℝ φ y (basisVec i)
  have he : (fun i => fderiv ℝ η y (basisVec i)) = a • ((π / 2) • p) := by
    funext i
    dsimp only [η]
    rw [fderiv_sin (hd.differentiable (by simp) y),
      fderiv_const_mul (hφ.differentiable (by simp) y)]
    rfl
  have ha : a ^ 2 ≤ 1 := by
    simpa only [sq_abs, one_pow] using pow_le_pow_left₀ (abs_nonneg a)
      (Real.abs_cos_le_one (π / 2 * φ y)) 2
  rw [he]
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [HilbertVec.norm_sq_ofVec]
  change vecNormSq (a • ((π / 2) • p)) ≤ _
  rw [vecNormSq_smul, vecNormSq_smul]
  calc
    _ ≤ 1 * ((π / 2) ^ 2 * (K : ℝ) ^ 2) :=
      mul_le_mul ha (mul_le_mul_of_nonneg_left (hg y) (sq_nonneg _))
        (mul_nonneg (sq_nonneg _) (vecNormSq_nonneg _)) zero_le_one
    _ = _ := by change 1 * ((π / 2) ^ 2 * (4 * (R - r)⁻¹) ^ 2) = _; ring

end SpontaneousStochasticity.UniformRates.LevelEnergy
