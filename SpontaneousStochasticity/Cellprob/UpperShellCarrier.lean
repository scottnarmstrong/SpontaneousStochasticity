module

public import SpontaneousStochasticity.Cellprob.UpperShellMoment
public import Algsuperdiff.Section3.Provider.BadEvents.IncrementBridge
import SpontaneousStochasticity.Viscous.Data.Series
import Algsuperdiff.Section3.Provider.Stream.ShellDerivativeControl

/-! # The rescaled upper-shell field as an ABK skew perturbation -/

public section

namespace SpontaneousStochasticity.Cellprob

open Homogenization MeasureTheory
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Frozen.Section24
open Algsuperdiff.Section3.Provider.BadEvents
open SpontaneousStochasticity.ABKHomogenization
open scoped Matrix.Norms.Elementwise ENNReal

/-- The upper-shell sum takes values in the skew matrices. -/
theorem cellprob_upperShellField_skew {d : ℕ} {gamma : ℝ} (j : OmegaReg d gamma)
    (m : ℤ) (z x : Vec d) :
    matTranspose (upperShellField j m z x) = -upperShellField j m z x := by
  let f (n : ℕ) := j.1 (m + 1 + (n : ℤ)) x - j.1 (m + 1 + (n : ℤ)) z
  have he (n : ℕ) : (f n).transpose = -f n := by
    change Matrix.transpose (j.1 (m + 1 + (n : ℤ)) x - j.1 (m + 1 + (n : ℤ)) z) = _
    rw [Matrix.transpose_sub, show Matrix.transpose (j.1 (m + 1 + (n : ℤ)) x) = _
      from (j.1 _).skew x, show Matrix.transpose (j.1 (m + 1 + (n : ℤ)) z) = _
      from (j.1 _).skew z]
    dsimp only [f]
    abel
  change Matrix.transpose (∑' n, f n) = -(∑' n, f n)
  rw [Matrix.transpose_tsum]
  simp_rw [he, tsum_neg]

/-- Package the proved continuous derivatives of the same upper-shell sum
as an ABK shell field. -/
@[expose] noncomputable def cellUpperShellField {d : ℕ} {gamma : ℝ} (hg : gamma < 1)
    (j : OmegaReg d gamma) (m : ℤ) (z : Vec d) : ShellField d := by
  let f := upperShellField j m z
  let D := fderiv ℝ f
  let H := fderiv ℝ D
  have hf : ContDiff ℝ 2 f := upperShellField_contDiff hg j m z
  have hD : ContDiff ℝ 1 D := ((contDiff_succ_iff_fderiv (n := 1)).1 hf).2.2
  refine ⟨(⟨f, hf.continuous⟩, ⟨D, hD.continuous⟩,
    ⟨H, hD.continuous_fderiv (by norm_num)⟩), ?_, ?_, ?_⟩
  · intro x
    exact (hf.differentiable (by norm_num) x).hasFDerivAt
  · intro x
    exact (hD.differentiable (by norm_num) x).hasFDerivAt
  · intro x i k
    exact congrFun (congrFun (cellprob_upperShellField_skew j m z x) k) i

/-- The rescaled coefficient perturbation at the point `z + 3^m x`. -/
@[expose] noncomputable def cellUpperShellUnitPerturbation {d : ℕ} {gamma : ℝ} (hg : gamma < 1)
    (j : OmegaReg d gamma) (m : ℤ) (z : Vec d) : UnitCubeSkewW2Infinity d :=
  shellFieldUnitCube
    (ShellField.spatialScale ((3 : ℝ) ^ m) (ShellField.translate z (cellUpperShellField hg j m z)))

/-- The perturbation carrier has exactly the recentered upper-shell values
after the affine spatial change of variables. -/
theorem cellUpperShellUnitPerturbation_apply {d : ℕ} {gamma : ℝ} (hg : gamma < 1)
    (j : OmegaReg d gamma) (m : ℤ) (z x : Vec d) :
    (cellUpperShellUnitPerturbation hg j m z).toLInfSkewMatrixFieldOn.1.1 x =
      upperShellField j m z (z + (3 : ℝ) ^ m • x) := by
  change ShellField.spatialScale ((3 : ℝ) ^ m)
    (ShellField.translate z (cellUpperShellField hg j m z)) x = _
  rw [ShellField.spatialScale_apply, ShellField.translate_apply, add_comm]
  rfl

end SpontaneousStochasticity.Cellprob
