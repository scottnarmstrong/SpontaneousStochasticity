module

public import SpontaneousStochasticity.Blocks.Fields
public import Algsuperdiff.Section3.Provider.Stream.LargeCubeW1Inf
import SpontaneousStochasticity.Gridholder.ABK
import Algsuperdiff.Section5.Support.ShellPerturbation

/-! # The finite-block derivative gauge

The first and second derivatives are finite sums of the stored shell
derivatives. Their cube suprema are bounded by the summed single-shell gauges.
-/

public section

namespace SpontaneousStochasticity.Blocks

open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3.Cutoff
open Algsuperdiff.Section3.Provider.Stream Algsuperdiff.Section5.Support Homogenization
open scoped Matrix.Norms.Elementwise

variable {d : ℕ}

private theorem shell_sum_apply_eq_increment (j : ShellSequence d) (n b : ℤ)
    (x : Vec d) :
    ShellField.sum (Finset.Ioc n b) j x = finiteShellIncrement j n b x := by
  rw [finiteShellIncrement_eq_sum]
  rfl

private theorem scale_shell_sum_deriv (c : ℝ) (j : ShellSequence d) (n b : ℤ) :
    fderiv ℝ (fun x => c • finiteShellIncrement j n b x) =
      fun x => (ShellField.scale c (ShellField.sum (Finset.Ioc n b) j)).deriv x := by
  funext x
  let f := ShellField.scale c (ShellField.sum (Finset.Ioc n b) j)
  have heq : (fun y => c • finiteShellIncrement j n b y) = f := by
    funext y
    rw [ShellField.scale_apply, shell_sum_apply_eq_increment]
  rw [heq]
  exact (f.hasFDerivAt x).fderiv

private theorem scale_shell_sum_secondDeriv (c : ℝ) (j : ShellSequence d) (n b : ℤ) :
    fderiv ℝ (fderiv ℝ (fun x => c • finiteShellIncrement j n b x)) =
      fun x => (ShellField.scale c (ShellField.sum (Finset.Ioc n b) j)).secondDeriv x := by
  rw [scale_shell_sum_deriv]
  funext x
  exact ((ShellField.scale c (ShellField.sum (Finset.Ioc n b) j)).deriv_hasFDerivAt x).fderiv

/-- The scaled derivative size of a finite normalized increment is bounded by
the sum of the translated single-shell sizes at the same observation scale. -/
theorem blockDerivativeSize_le_sum (ell : ℤ) (z : Vec d) {c : ℝ} (hc : 0 ≤ c)
    (j : ShellSequence d) (n b : ℤ) :
    blockDerivativeSize ell z (fun x => c • finiteShellIncrement j n b x) ≤
      c * ∑ k ∈ Finset.Ioc n b, largeCubeDerivGauge ell ell (ShellField.translate z (j k)) := by
  let Q := openCube z ((3 : ℝ) ^ ell)
  let D k := localCubeDerivNorm ell (ShellField.translate z (j k))
  let E k := localCubeSecondDerivNorm ell (ShellField.translate z (j k))
  have hQ : Nonempty Q := ⟨⟨z, by
    intro i _
    change z i - (3 : ℝ) ^ ell / 2 < z i ∧ z i < z i + (3 : ℝ) ^ ell / 2
    exact ⟨sub_lt_self _ (by positivity), lt_add_of_pos_right _ (by positivity)⟩⟩⟩
  have hfirst (x : Q) : ShellField.matrixDerivativeNorm
      (fderiv ℝ (fun y => c • finiteShellIncrement j n b y) x.1) ≤
        c * ∑ k ∈ Finset.Ioc n b, D k := by
    rw [congrFun (scale_shell_sum_deriv c j n b) x.1]
    rw [ShellField.scale_deriv, matrixDerivativeNorm_smul_of_nonneg hc]
    apply mul_le_mul_of_nonneg_left _ hc
    refine (matrixDerivativeNorm_deriv_sum_le _ _ _).trans (Finset.sum_le_sum fun k _ => ?_)
    exact matrixDerivativeNorm_deriv_le_localCubeDerivNorm_at z ell (j k)
      ((Gridholder.gridholder_cubeSetAt_eq_openCube z ell).symm ▸ x.2)
  have hsecond (x : Q) : ShellField.matrixSecondDerivativeNorm
      (fderiv ℝ (fderiv ℝ (fun y => c • finiteShellIncrement j n b y)) x.1) ≤
        c * ∑ k ∈ Finset.Ioc n b, E k := by
    have hx := congrFun (scale_shell_sum_secondDeriv c j n b) x.1
    have hbound : ShellField.matrixSecondDerivativeNorm
        ((ShellField.scale c (ShellField.sum (Finset.Ioc n b) j)).secondDeriv x.1) ≤
          c * ∑ k ∈ Finset.Ioc n b, E k := by
      rw [ShellField.scale_secondDeriv, matrixSecondDerivativeNorm_smul_of_nonneg hc]
      apply mul_le_mul_of_nonneg_left _ hc
      refine (matrixSecondDerivativeNorm_secondDeriv_sum_le _ _ _).trans
        (Finset.sum_le_sum fun k _ => ?_)
      exact matrixSecondDerivativeNorm_secondDeriv_le_localCubeSecondDerivNorm_at z ell (j k)
        ((Gridholder.gridholder_cubeSetAt_eq_openCube z ell).symm ▸ x.2)
    exact hx.symm ▸ hbound
  unfold blockDerivativeSize
  calc
    _ ≤ (3 : ℝ) ^ ell * (c * ∑ k ∈ Finset.Ioc n b, D k) +
        (3 : ℝ) ^ (2 * ell) * (c * ∑ k ∈ Finset.Ioc n b, E k) :=
      add_le_add (mul_le_mul_of_nonneg_left (ciSup_le hfirst) (by positivity))
        (mul_le_mul_of_nonneg_left (ciSup_le hsecond) (by positivity))
    _ = _ := by
      simp only [largeCubeDerivGauge, ← Finset.sum_add_distrib, Finset.mul_sum]
      ring_nf
      rfl

end SpontaneousStochasticity.Blocks
