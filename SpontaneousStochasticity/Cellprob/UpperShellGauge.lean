module

public import SpontaneousStochasticity.Cellprob.UpperShellCarrier
import SpontaneousStochasticity.Gridholder.ABK
import Algsuperdiff.Section5.Support.EssentialSupremum
import Mathlib.Analysis.Normed.Group.Bounded

/-! # The rescaled perturbation's derivative gauge is bounded by the cell budget -/

public section

namespace SpontaneousStochasticity.Cellprob

open Homogenization MeasureTheory
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3.Provider.BadEvents
open Algsuperdiff.Section3.Provider.Stream Algsuperdiff.Section5.Support
open SpontaneousStochasticity.ABKHomogenization
open scoped ENNReal Matrix.Norms.Elementwise

private theorem affine_unitCube_mem_openCube {d : ℕ} (m : ℤ) (z : Vec d)
    (x : ShellField.UnitOpenCubePoint d) :
    (3 : ℝ) ^ m • x.1 + z ∈ openCube z ((3 : ℝ) ^ m) := by
  have hx : (3 : ℝ) ^ m • x.1 ∈ openCubeSet (originCube d m) := by
    rw [openCubeSet_originCube_eq_smul_originCube_zero, cubeScaleFactor_originCube]
    exact ⟨x.1, x.2, rfl⟩
  intro i _
  have hi := hx i
  simp only [openCubeSet, originCube, cubeScaleFactor, Pi.zero_apply] at hi
  change z i - (3 : ℝ) ^ m / 2 < ((3 : ℝ) ^ m • x.1) i + z i ∧
    ((3 : ℝ) ^ m • x.1) i + z i < z i + (3 : ℝ) ^ m / 2
  constructor <;> linarith only [hi.1, hi.2]

private theorem continuous_cube_essSup_bound {d : ℕ} (m : ℤ) (z : Vec d)
    {f : Vec d → ℝ} (hf : Continuous f) :
    let U := openCube z ((3 : ℝ) ^ m)
    eLpNorm f ⊤ (volume.restrict U) ≠ ⊤ ∧
      ∀ x ∈ U, ENNReal.ofReal ‖f x‖ ≤ eLpNorm f ⊤ (volume.restrict U) := by
  intro U
  have hU : IsOpen U := by
    rw [show U = cubeSetAt z m from (Gridholder.gridholder_cubeSetAt_eq_openCube z m).symm]
    exact isOpen_cubeSetAt z m
  have hb : Bornology.IsBounded U := by
    have hr : 0 < (3 : ℝ) ^ m / 2 := by positivity
    have he : Metric.ball z ((3 : ℝ) ^ m / 2) = U := by
      rw [ball_pi _ hr]
      simp only [U, openCube, Real.ball_eq_Ioo]
    exact he ▸ Metric.isBounded_ball
  obtain ⟨C, hC⟩ := hb.isCompact_closure.exists_bound_of_continuousOn (f := f) hf.continuousOn
  rw [eLpNorm_top_restrict_eq_supNormOn hU hf.continuousOn]
  constructor
  · have hle : supNormOn U f ≤ ENNReal.ofReal C := by
      exact iSup_le fun x => iSup_le fun hx => ENNReal.ofReal_le_ofReal (hC x (subset_closure hx))
    exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top hle
  · intro x hx
    exact (le_iSup (fun _ : x ∈ U => ENNReal.ofReal ‖f x‖) hx).trans
      (le_iSup (fun y : Vec d => ⨆ _ : y ∈ U, ENNReal.ofReal ‖f y‖) x)

private theorem weighted_value_le_sum {s t a : ℝ} (hs : 0 ≤ s) (ha : 0 ≤ a)
    {F H : ℝ≥0∞} (hF : F ≠ ⊤) (hH : H ≠ ⊤)
    (h : ENNReal.ofReal a ≤ F) :
    s * a ≤ (ENNReal.ofReal s * F + ENNReal.ofReal t * H).toReal := by
  have hb : (ENNReal.ofReal s * F + ENNReal.ofReal t * H) ≠ ⊤ :=
    ENNReal.add_ne_top.mpr
      ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top hF, ENNReal.mul_ne_top ENNReal.ofReal_ne_top hH⟩
  have hle : ENNReal.ofReal (s * a) ≤ ENNReal.ofReal s * F + ENNReal.ofReal t * H := by
    rw [ENNReal.ofReal_mul hs]
    exact (mul_le_mul_right h _).trans le_self_add
  exact (ENNReal.toReal_ofReal (mul_nonneg hs ha)).symm.trans_le (ENNReal.toReal_mono hb hle)

private theorem cellUpperShell_first_le_budget {d : ℕ} {gamma : ℝ}
    (hg : gamma < 1) (j : OmegaReg d gamma) (m : ℤ) (z : Vec d)
    {x : Vec d} (hx : x ∈ openCube z ((3 : ℝ) ^ m)) :
    (3 : ℝ) ^ m * ShellField.matrixDerivativeNorm (fderiv ℝ (upperShellField j m z) x) ≤
      (cellUpperShellBudget j m z).toReal := by
  let f := upperShellField j m z
  let F (x : Vec d) := ShellField.matrixDerivativeNorm (fderiv ℝ f x)
  let H (x : Vec d) := ShellField.matrixSecondDerivativeNorm (fderiv ℝ (fderiv ℝ f) x)
  have hc : ContDiff ℝ 2 f := upperShellField_contDiff hg j m z
  have hF : Continuous F :=
    ShellField.matrixDerivativeNorm_continuous.comp (hc.continuous_fderiv (by norm_num))
  have hH : Continuous H := ShellField.matrixSecondDerivativeNorm_continuous.comp
    ((((contDiff_succ_iff_fderiv (n := 1)).1 hc).2.2).continuous_fderiv (by norm_num))
  obtain ⟨hFfin, hFbound⟩ := continuous_cube_essSup_bound m z hF
  obtain ⟨hHfin, _⟩ := continuous_cube_essSup_bound m z hH
  have hF0 : 0 ≤ F x := ShellField.matrixDerivativeNorm_nonneg _
  have hx' : ENNReal.ofReal (F x) ≤ eLpNorm F ⊤ (volume.restrict (openCube z ((3 : ℝ) ^ m))) := by
    simpa only [Real.norm_eq_abs, abs_of_nonneg hF0]
      using hFbound x hx
  exact weighted_value_le_sum (zpow_nonneg (by norm_num) _)
    (ShellField.matrixDerivativeNorm_nonneg _) hFfin hHfin hx'

private theorem cellUpperShell_second_le_budget {d : ℕ} {gamma : ℝ}
    (hg : gamma < 1) (j : OmegaReg d gamma) (m : ℤ) (z : Vec d)
    {x : Vec d} (hx : x ∈ openCube z ((3 : ℝ) ^ m)) :
    ((3 : ℝ) ^ m) ^ (2 : ℕ) *
      ShellField.matrixSecondDerivativeNorm (fderiv ℝ (fderiv ℝ (upperShellField j m z)) x) ≤
        (cellUpperShellBudget j m z).toReal := by
  let f := upperShellField j m z
  let F (x : Vec d) := ShellField.matrixDerivativeNorm (fderiv ℝ f x)
  let H (x : Vec d) := ShellField.matrixSecondDerivativeNorm (fderiv ℝ (fderiv ℝ f) x)
  let U := openCube z ((3 : ℝ) ^ m)
  have hc : ContDiff ℝ 2 f := upperShellField_contDiff hg j m z
  have hF : Continuous F :=
    ShellField.matrixDerivativeNorm_continuous.comp (hc.continuous_fderiv (by norm_num))
  have hH : Continuous H := ShellField.matrixSecondDerivativeNorm_continuous.comp
    ((((contDiff_succ_iff_fderiv (n := 1)).1 hc).2.2).continuous_fderiv (by norm_num))
  obtain ⟨hFfin, _⟩ := continuous_cube_essSup_bound m z hF
  obtain ⟨hHfin, hHbound⟩ := continuous_cube_essSup_bound m z hH
  have hH0 : 0 ≤ H x := ShellField.matrixSecondDerivativeNorm_nonneg _
  have hx' : ENNReal.ofReal (H x) ≤ eLpNorm H ⊤ (volume.restrict U) := by
    simpa only [Real.norm_eq_abs, abs_of_nonneg hH0]
      using hHbound x hx
  have hPow : ((3 : ℝ) ^ m) ^ (2 : ℕ) = (3 : ℝ) ^ (2 * m : ℤ) := by
    rw [mul_comm, zpow_mul, zpow_ofNat]
  change ((3 : ℝ) ^ m) ^ (2 : ℕ) * H x ≤
    (ENNReal.ofReal ((3 : ℝ) ^ m) * eLpNorm F ⊤ (volume.restrict U) +
      ENNReal.ofReal ((3 : ℝ) ^ (2 * m : ℤ)) * eLpNorm H ⊤ (volume.restrict U)).toReal
  rw [hPow, add_comm]
  exact weighted_value_le_sum (zpow_nonneg (by norm_num) _)
    (ShellField.matrixSecondDerivativeNorm_nonneg _) hHfin hFfin hx'

/-- The chain-rule factors `3^m` and `3^(2m)` are exactly the weights in
the large-shell budget on the unscaled cell. -/
theorem cellUpperShellUnitPerturbation_gradient_le {d : ℕ} {gamma : ℝ}
    (hg : gamma < 1) (j : OmegaReg d gamma) (m : ℤ) (z : Vec d) :
    (cellUpperShellUnitPerturbation hg j m z).gradientW1Infinity ≤
      (cellUpperShellBudget j m z).toReal := by
  let r := (3 : ℝ) ^ m
  have hr : 0 < r := by dsimp [r]; positivity
  let g := ShellField.spatialScale r (ShellField.translate z (cellUpperShellField hg j m z))
  have hD (x : ShellField.UnitOpenCubePoint d) :
      ShellField.matrixDerivativeNorm (g.deriv x.1) ≤ (cellUpperShellBudget j m z).toReal := by
    dsimp only [g]
    rw [ShellField.spatialScale_deriv, ShellField.translate_deriv,
      matrixDerivativeNorm_smul_of_nonneg hr.le]
    exact cellUpperShell_first_le_budget hg j m z (affine_unitCube_mem_openCube m z x)
  have hDD (x : ShellField.UnitOpenCubePoint d) :
      ShellField.matrixSecondDerivativeNorm (g.secondDeriv x.1) ≤
        (cellUpperShellBudget j m z).toReal := by
    dsimp only [g]
    rw [ShellField.spatialScale_secondDeriv, ShellField.translate_secondDeriv,
      matrixSecondDerivativeNorm_smul_of_nonneg (sq_nonneg r)]
    exact cellUpperShell_second_le_budget hg j m z (affine_unitCube_mem_openCube m z x)
  change (shellFieldUnitCube g).gradientW1Infinity ≤ _
  refine (gradientW1Infinity_shellFieldUnitCube_le g).trans (max_le ?_ ?_)
  · exact (ShellField.unitCubeSecondDerivNorm_le_iff g _).2 ⟨ENNReal.toReal_nonneg, hDD⟩
  · unfold ShellField.unitCubeDerivNorm
    apply csSup_le (Set.range_nonempty _)
    rintro _ ⟨_ | x, rfl⟩
    · exact ENNReal.toReal_nonneg
    · exact hD x

end SpontaneousStochasticity.Cellprob
