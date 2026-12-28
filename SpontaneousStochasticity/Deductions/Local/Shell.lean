module

public import SpontaneousStochasticity.Deductions.Local.Iteration
public import SpontaneousStochasticity.ABKHomogenization.UpperShellSize
import SpontaneousStochasticity.Classical.CubeGeometry
import SpontaneousStochasticity.Gridholder.ABK
import Algsuperdiff.Section5.Support.ShellPerturbation
import Algsuperdiff.Section5.Support.EssentialSupremum
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality

/-! # Single-shell derivative gauges on an interior cube -/

public section

namespace SpontaneousStochasticity.Deductions.Local

open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3.Cutoff
open Algsuperdiff.Section3.Provider.Stream Algsuperdiff.Section5.Support
open Homogenization.Book.Ch02 Algsuperdiff.Section3
open Homogenization MeasureTheory BlockExpansion ABKHomogenization Interfaces.Blocksetup
open scoped ENNReal Matrix.Norms.Elementwise

variable {d : ℕ}

private theorem gaugeAt (m : ℤ) (z : Vec d) (f : Vec d → ℝ)
    (hc : Continuous f) (hn : ∀ x, 0 ≤ f x) {x : Vec d} (hx : x ∈ cube z m) :
    ENNReal.ofReal (f x) ≤ eLpNorm f ∞ (volume.restrict (cube z m)) := by
  have ho : IsOpen (cube z m) := by
    rw [cube, Classical.openCube_eq_supBall z (by positivity)]
    exact Metric.isOpen_ball
  rw [eLpNorm_top_restrict_eq_supNormOn ho hc.continuousOn]
  apply supNormOn_le_iff.mp (le_refl (supNormOn (cube z m) f)) x hx |>.trans'
  simp [Real.norm_eq_abs, abs_of_nonneg (hn x)]

/-- The order-one block gauge bounds both derivatives of a single translated shell. -/
theorem shellGauge (n : ℤ) (z : Vec d) (r : ℕ) (j : ShellSequence d) (a : ℝ) (ha : 0 ≤ a) :
    let m := n + (r : ℤ)
    let f := j (m+1)
    ENNReal.ofReal (a * ((3 : ℝ) ^ m * upperShellGauge n z r j)) ≤
      ENNReal.ofReal 3 * forcingHolderGauge m 1 (cube z (n+1)) (a • (f : Vec d → Mat d)) := by
  intro m f
  let D := fun x => ShellField.matrixDerivativeNorm (fderiv ℝ (a • (f : Vec d → Mat d)) x)
  let H := fun x => ShellField.matrixSecondDerivativeNorm
    (fderiv ℝ (fderiv ℝ (a • (f : Vec d → Mat d))) x)
  have hF : fderiv ℝ (a • (f : Vec d → Mat d)) = a • fderiv ℝ f := by
    funext x
    exact fderiv_const_smul (f.hasFDerivAt x).differentiableAt a
  have hG (x : Vec d) : fderiv ℝ (fderiv ℝ (a • (f : Vec d → Mat d))) x =
      a • fderiv ℝ (fderiv ℝ f) x := by
    rw [hF]
    exact fderiv_const_smul
      (((f.contDiff_two.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)) x) a
  have hd₁ : fderiv ℝ f = f.deriv := funext fun x => (f.hasFDerivAt x).fderiv
  have hd₂ : fderiv ℝ (fderiv ℝ f) = f.secondDeriv := by
    rw [hd₁]
    exact funext fun x => (f.deriv_hasFDerivAt x).fderiv
  have hf := f.contDiff_two.const_smul a
  have hx {x : Vec d} (h : x ∈ openCubeSet
      (originCube d (n+1))) : x + z ∈ cube z (n+1) := by
    rw [cube, ← Gridholder.gridholder_cubeSetAt_eq_openCube, mem_cubeSetAt_iff, add_sub_cancel_right]
    exact h
  let μ := volume.restrict (cube z (n+1))
  have hd : ENNReal.ofReal (a * localCubeDerivNorm (n+1) (ShellField.translate z f)) ≤
      eLpNorm D ∞ μ := by
    by_cases ht : eLpNorm D ∞ μ = ⊤
    · rw [ht]; exact le_top
    rw [← ENNReal.ofReal_toReal ht]
    apply ENNReal.ofReal_le_ofReal
    by_cases hz : a = 0
    · rw [hz, zero_mul]; exact ENNReal.toReal_nonneg
    rw [mul_comm a, ← le_div_iff₀ (lt_of_le_of_ne ha (Ne.symm hz))]
    refine localCubeDerivNorm_le_of_forall _ _ (by positivity) ?_
    intro x h
    rw [ShellField.translate_deriv, le_div_iff₀ (lt_of_le_of_ne ha (Ne.symm hz)), mul_comm]
    have hb := gaugeAt (n+1) z D
      (ShellField.matrixDerivativeNorm_continuous.comp (hf.continuous_fderiv (by norm_num)))
      (fun _ => ShellField.matrixDerivativeNorm_nonneg _) (hx h)
    apply (ENNReal.ofReal_le_iff_le_toReal ht).mp
    simpa only [D, hF, hd₁, Pi.smul_apply, matrixDerivativeNorm_smul_of_nonneg ha] using hb
  have hh : ENNReal.ofReal (a * localCubeSecondDerivNorm (n+1) (ShellField.translate z f)) ≤
      eLpNorm H ∞ μ := by
    by_cases ht : eLpNorm H ∞ μ = ⊤
    · rw [ht]; exact le_top
    rw [← ENNReal.ofReal_toReal ht]
    apply ENNReal.ofReal_le_ofReal
    by_cases hz : a = 0
    · rw [hz, zero_mul]; exact ENNReal.toReal_nonneg
    rw [mul_comm a, ← le_div_iff₀ (lt_of_le_of_ne ha (Ne.symm hz))]
    refine localCubeSecondDerivNorm_le_of_forall _ _ (by positivity) ?_
    intro x h
    rw [ShellField.translate_secondDeriv, le_div_iff₀ (lt_of_le_of_ne ha (Ne.symm hz)), mul_comm]
    have hb := gaugeAt (n+1) z H
      (ShellField.matrixSecondDerivativeNorm_continuous.comp ((hf.fderiv_right (m := 1) (by norm_num)).continuous_fderiv (by norm_num)))
      (fun _ => ShellField.matrixSecondDerivativeNorm_nonneg _) (hx h)
    apply (ENNReal.ofReal_le_iff_le_toReal ht).mp
    change ENNReal.ofReal (H (x + z)) ≤ _ at hb
    unfold H at hb
    have e := (congrArg ShellField.matrixSecondDerivativeNorm (hG (x + z))).trans
      (matrixSecondDerivativeNorm_smul_of_nonneg ha _)
    rw [hd₂] at e
    exact (congrArg ENNReal.ofReal e.symm).trans_le hb

  have he : n + 1 + (r : ℤ) = m + 1 := by unfold m; omega
  have hw : (3 : ℝ) ^ (n + 1) ≤ 3 * (3 : ℝ) ^ m := by
    rw [mul_comm, ← zpow_add_one₀ (by norm_num : (3 : ℝ) ≠ 0)]
    exact zpow_le_zpow_right₀ (by norm_num) (by unfold m; omega)
  simp only [upperShellGauge, he, forcingHolderGauge, inv_one, ENNReal.ofReal_one, one_mul,
    mul_add, two_mul, zpow_add₀ (by norm_num : (3 : ℝ) ≠ 0) m m]
  rw [ENNReal.ofReal_add (by have := localCubeDerivNorm_nonneg (n+1) (ShellField.translate z f); positivity)
    (by have := localCubeSecondDerivNorm_nonneg (n+1) (ShellField.translate z f); positivity)]
  refine add_le_add ?_ ?_
  · rw [mul_left_comm, ENNReal.ofReal_mul (by positivity)]
    exact (mul_le_mul_right hd _).trans (le_mul_of_one_le_left' (by norm_num))
  · have hb := mul_le_mul_of_nonneg_right hw (localCubeSecondDerivNorm_nonneg (n+1)
      (ShellField.translate z f))
    refine (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hb (by positivity : 0 ≤ (3 : ℝ) ^ m)) ha)).trans ?_
    rw [show ∀ x : ℝ, a * ((3 : ℝ)^m * (3 * (3 : ℝ)^m * x)) =
      3 * ((3 : ℝ)^m * (3 : ℝ)^m * (a * x)) by intro x; ring,
      ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_mul (by positivity)]
    exact mul_le_mul_right (mul_le_mul_right hh _) _

end SpontaneousStochasticity.Deductions.Local
