module

public import SpontaneousStochasticity.ABKHomogenization.UpperShells
public import SpontaneousStochasticity.Statements.Defs.OpenCube
public import Algsuperdiff.Section3.Provider.Stream.ShellDerivativeControl
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import SpontaneousStochasticity.Gridholder.ABK
import Algsuperdiff.Section3.Provider.Stream.ShellBounds
import Algsuperdiff.Section5.Support.ShellPerturbation
import Algsuperdiff.Section5.Support.EssentialSupremum
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Algsuperdiff.Section3.Provider.BadEvents.IncrementGaugeTwoIndex

/-! # Derivative size of the upper shells

Use the Euclidean derivative norms on the open cube of scale `n + 1`.
Continuous derivatives make the spatial supremum equal to the essential
supremum there. The finite-shell derivative gauges dominate the limit.
-/

public section

namespace SpontaneousStochasticity.ABKHomogenization

open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3.Provider.Stream
open Algsuperdiff.Section5.Support MeasureTheory Homogenization Filter
open scoped ENNReal Topology Matrix.Norms.Elementwise

noncomputable section

variable {d : ℕ} {gamma : ℝ}

/-- The weighted first- and second-derivative size of the upper-shell sum. -/
@[expose] def upperShellSize (j : OmegaReg d gamma) (n : ℤ) (z : Vec d) : ℝ≥0∞ :=
  let U := openCube z ((3 : ℝ) ^ (n + 1))
  let D := fderiv ℝ (upperShellField j n z)
  let H := fderiv ℝ D
  ENNReal.ofReal ((3 : ℝ) ^ n) *
      (⨆ x : U, ENNReal.ofReal (ShellField.matrixDerivativeNorm (D x.1))) +
    ENNReal.ofReal ((3 : ℝ) ^ (2 * n : ℤ)) *
      (⨆ x : U, ENNReal.ofReal (ShellField.matrixSecondDerivativeNorm (H x.1)))

/-- The upper-shell size uses the essential suprema of the two continuous
derivatives on the paper's observation cube. -/
theorem upperShellSize_eq_eLpNorm (hg : gamma < 1) (j : OmegaReg d gamma)
    (n : ℤ) (z : Vec d) :
    let U := openCube z ((3 : ℝ) ^ (n + 1))
    let D := fderiv ℝ (upperShellField j n z)
    let H := fderiv ℝ D
    upperShellSize j n z =
      ENNReal.ofReal ((3 : ℝ) ^ n) *
        eLpNorm (fun x => ShellField.matrixDerivativeNorm (D x)) ⊤ (volume.restrict U) +
      ENNReal.ofReal ((3 : ℝ) ^ (2 * n : ℤ)) *
        eLpNorm (fun x => ShellField.matrixSecondDerivativeNorm (H x)) ⊤ (volume.restrict U) := by
  intro U D H
  have hU : IsOpen U := by
    change IsOpen (openCube z ((3 : ℝ) ^ (n + 1)))
    rw [← SpontaneousStochasticity.Gridholder.gridholder_cubeSetAt_eq_openCube]
    exact isOpen_cubeSetAt z (n + 1)
  have hc := upperShellField_contDiff hg j n z
  have hD : Continuous D := hc.continuous_fderiv (by norm_num)
  have hH : Continuous H :=
    ((contDiff_succ_iff_fderiv (n := 1)).mp hc).2.2.continuous_fderiv (by norm_num)
  let F (x : Vec d) := ShellField.matrixDerivativeNorm (D x)
  let G (x : Vec d) := ShellField.matrixSecondDerivativeNorm (H x)
  have hF : Continuous F := ShellField.matrixDerivativeNorm_continuous.comp hD
  have hG : Continuous G := ShellField.matrixSecondDerivativeNorm_continuous.comp hH
  have hFE : eLpNorm F ⊤ (volume.restrict U) = ⨆ x : U, ENNReal.ofReal (F x) := by
    refine (eLpNorm_top_restrict_eq_supNormOn hU hF.continuousOn).trans ?_
    simp only [supNormOn, iSup_subtype, Real.norm_eq_abs, F,
      abs_of_nonneg (ShellField.matrixDerivativeNorm_nonneg _)]
  have hGE : eLpNorm G ⊤ (volume.restrict U) = ⨆ x : U, ENNReal.ofReal (G x) := by
    refine (eLpNorm_top_restrict_eq_supNormOn hU hG.continuousOn).trans ?_
    simp only [supNormOn, iSup_subtype, Real.norm_eq_abs]
    refine iSup_congr fun x => iSup_congr fun _ => ?_
    exact congrArg ENNReal.ofReal (abs_of_nonneg (ShellField.matrixSecondDerivativeNorm_nonneg (H x)))
  exact congrArg₂ (· + ·)
    (congrArg (ENNReal.ofReal ((3 : ℝ) ^ n) * ·) hFE.symm)
    (congrArg (ENNReal.ofReal ((3 : ℝ) ^ (2 * n : ℤ)) * ·) hGE.symm)

/-- The nonnegative shell gauge controlling both derivative terms after
factoring out the side length of scale `n`. -/
@[expose] def upperShellGauge (n : ℤ) (z : Vec d) (r : ℕ) (j : ShellSequence d) : ℝ :=
  let q := ShellField.translate z (j (n + 1 + (r : ℤ)))
  localCubeDerivNorm (n + 1) q + (3 : ℝ) ^ (n + 1) * localCubeSecondDerivNorm (n + 1) q

theorem upperShellGauge_nonneg (n : ℤ) (z : Vec d) (r : ℕ) (j : ShellSequence d) :
    0 ≤ upperShellGauge n z r j := shellDerivGauge_nonneg _ _

theorem upperShellGauge_measurable (n : ℤ) (z : Vec d) (r : ℕ) :
    Measurable (upperShellGauge n z r) :=
  (measurable_shellDerivGauge (n + 1)).comp
    ((ShellField.measurable_translate z).comp (ShellField.measurable_shellCoordinate _))

private theorem upperShellSize_measurablePartial (n : ℤ) (N : ℕ) :
    Measurable (fun j : OmegaReg d gamma =>
      ShellField.sum (Finset.range N) (fun r => j.1 (n + 1 + (r : ℤ)))) := by
  let b (r : ℕ) := n + 1 + (r : ℤ)
  let S := (Finset.range N).image b
  have hb : Function.Injective b := by
    intro r r' h
    dsimp only [b] at h
    omega
  have he (j : OmegaReg d gamma) :
      ShellField.sum (Finset.range N) (fun r => j.1 (b r)) = ShellField.sum S j.1 := by
    apply ShellField.ext
    intro x
    simp only [ShellField.sum_apply, S]
    rw [Finset.sum_image (fun _ _ _ _ h => hb h)]
  have hm : Measurable (fun j : OmegaReg d gamma => ShellField.sum S j.1) :=
    (Algsuperdiff.Section3.Provider.BadEvents.measurable_shellFieldSum S).comp measurable_subtype_coe
  have hfun : (fun j : OmegaReg d gamma =>
      ShellField.sum (Finset.range N) (fun r => j.1 (n + 1 + (r : ℤ)))) =
      (fun j : OmegaReg d gamma => ShellField.sum S j.1) := funext he
  rw [hfun]
  exact hm

private theorem upperShellSize_measurableDerivPoint (hg : gamma < 1)
    (n : ℤ) (z x : Vec d) :
    Measurable (fun j : OmegaReg d gamma => ShellField.matrixDerivativeNorm
      (fderiv ℝ (upperShellField j n z) x)) := by
  let eval (q : ShellField d) := ShellField.matrixDerivativeNorm (q.deriv x)
  have he : Continuous eval :=
    ShellField.matrixDerivativeNorm_continuous.comp (ShellField.continuous_eval_deriv x)
  apply measurable_of_tendsto_metrizable
    (f := fun N (j : OmegaReg d gamma) => eval
      (ShellField.sum (Finset.range N) (fun r => j.1 (n + 1 + (r : ℤ)))))
  · intro N
    exact he.measurable.comp (upperShellSize_measurablePartial n N)
  · rw [tendsto_pi_nhds]
    intro j
    exact ShellField.matrixDerivativeNorm_continuous.continuousAt.tendsto.comp
      ((upperShellField_derivatives_tendstoLocallyUniformly hg j n z).1.tendstoLocallyUniformlyOn
        (s := Set.univ) |>.tendsto_at (Set.mem_univ x))

private theorem upperShellSize_measurableHessianPoint (hg : gamma < 1)
    (n : ℤ) (z x : Vec d) :
    Measurable (fun j : OmegaReg d gamma => ShellField.matrixSecondDerivativeNorm
      (fderiv ℝ (fderiv ℝ (upperShellField j n z)) x)) := by
  let eval (q : ShellField d) := ShellField.matrixSecondDerivativeNorm (q.secondDeriv x)
  have he : Continuous eval :=
    ShellField.matrixSecondDerivativeNorm_continuous.comp (ShellField.continuous_eval_secondDeriv x)
  apply measurable_of_tendsto_metrizable
    (f := fun N (j : OmegaReg d gamma) => eval
      (ShellField.sum (Finset.range N) (fun r => j.1 (n + 1 + (r : ℤ)))))
  · intro N
    exact he.measurable.comp (upperShellSize_measurablePartial n N)
  · rw [tendsto_pi_nhds]
    intro j
    exact ShellField.matrixSecondDerivativeNorm_continuous.continuousAt.tendsto.comp
      ((upperShellField_derivatives_tendstoLocallyUniformly hg j n z).2.tendstoLocallyUniformlyOn
        (s := Set.univ) |>.tendsto_at (Set.mem_univ x))

/-- The derivative size as a function of the regular shell sample is measurable. -/
theorem upperShellSize_measurable (hg : gamma < 1) (n : ℤ) (z : Vec d) :
    Measurable (fun j : OmegaReg d gamma => upperShellSize j n z) := by
  let U := openCube z ((3 : ℝ) ^ (n + 1))
  let F (x : U) (j : OmegaReg d gamma) :=
    ENNReal.ofReal (ShellField.matrixDerivativeNorm (fderiv ℝ (upperShellField j n z) x.1))
  let G (x : U) (j : OmegaReg d gamma) :=
    ENNReal.ofReal (ShellField.matrixSecondDerivativeNorm
      (fderiv ℝ (fderiv ℝ (upperShellField j n z)) x.1))
  have hF : Measurable (⨆ x, F x) := by
    refine measurable_iSup_of_lowerSemicontinuous
      (fun x => ENNReal.measurable_ofReal.comp (upperShellSize_measurableDerivPoint hg n z x.1)) ?_
    intro j
    exact (ENNReal.continuous_ofReal.comp (ShellField.matrixDerivativeNorm_continuous.comp
      (((upperShellField_contDiff hg j n z).continuous_fderiv (by norm_num)).comp
        continuous_subtype_val))).lowerSemicontinuous
  have hG : Measurable (⨆ x, G x) := by
    refine measurable_iSup_of_lowerSemicontinuous
      (fun x => ENNReal.measurable_ofReal.comp (upperShellSize_measurableHessianPoint hg n z x.1)) ?_
    intro j
    have h := ((contDiff_succ_iff_fderiv (n := 1)).mp (upperShellField_contDiff hg j n z)).2.2
    exact (ENNReal.continuous_ofReal.comp (ShellField.matrixSecondDerivativeNorm_continuous.comp
      ((h.continuous_fderiv (by norm_num)).comp continuous_subtype_val))).lowerSemicontinuous
  have hFm : Measurable (fun j => ⨆ x, F x j) :=
    (funext fun j => iSup_apply (f := F) (a := j)) ▸ hF
  have hGm : Measurable (fun j => ⨆ x, G x j) :=
    (funext fun j => iSup_apply (f := G) (a := j)) ▸ hG
  exact (measurable_const.mul hFm).add (measurable_const.mul hGm)

/-- The weighted derivative size is bounded by the supremum of nonnegative
finite partial sums of the translated shell gauges. -/
theorem upperShellSize_le_gaugeSup (hg : gamma < 1) (j : OmegaReg d gamma)
    (n : ℤ) (z : Vec d) :
    upperShellSize j n z ≤ ⨆ N : ℕ, ENNReal.ofReal
      (∑ r ∈ Finset.range N, (3 : ℝ) ^ n * upperShellGauge n z r j.1) := by
  let U := openCube z ((3 : ℝ) ^ (n + 1))
  have hU : cubeSetAt z (n + 1) = U :=
    SpontaneousStochasticity.Gridholder.gridholder_cubeSetAt_eq_openCube z (n + 1)
  have : Nonempty U := ⟨⟨z, hU ▸ mem_cubeSetAt_self z (n + 1)⟩⟩
  let A := (3 : ℝ) ^ n
  let B := (3 : ℝ) ^ (2 * n : ℤ)
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hAB : B ≤ A * (3 : ℝ) ^ (n + 1) := by
    have h := zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 3)
      (show 2 * n ≤ n + (n + 1) by omega)
    rw [zpow_add₀ (by norm_num : (3 : ℝ) ≠ 0)] at h
    exact h
  dsimp only [upperShellSize]
  simp only [ENNReal.mul_iSup, ENNReal.iSup_add, ENNReal.add_iSup]
  refine iSup_le fun y => iSup_le fun x => ?_
  let f (r : ℕ) := j.1 (n + 1 + (r : ℤ))
  let D (N : ℕ) := ShellField.matrixDerivativeNorm (∑ r ∈ Finset.range N, (f r).deriv x.1)
  let H (N : ℕ) := ShellField.matrixSecondDerivativeNorm
    (∑ r ∈ Finset.range N, (f r).secondDeriv y.1)
  have hD (N : ℕ) : D N ≤ ∑ r ∈ Finset.range N,
      localCubeDerivNorm (n + 1) (ShellField.translate z (f r)) := by
    have h := matrixDerivativeNorm_deriv_sum_le (Finset.range N) f x.1
    change D N ≤ _ at h
    exact h.trans (Finset.sum_le_sum fun r _ =>
      matrixDerivativeNorm_deriv_le_localCubeDerivNorm_at z (n + 1) (f r) (hU.symm ▸ x.2))
  have hH (N : ℕ) : H N ≤ ∑ r ∈ Finset.range N,
      localCubeSecondDerivNorm (n + 1) (ShellField.translate z (f r)) := by
    have h := matrixSecondDerivativeNorm_secondDeriv_sum_le (Finset.range N) f y.1
    change H N ≤ _ at h
    exact h.trans (Finset.sum_le_sum fun r _ =>
      matrixSecondDerivativeNorm_secondDeriv_le_localCubeSecondDerivNorm_at z (n + 1) (f r)
        (hU.symm ▸ y.2))
  have hDH (N : ℕ) : A * D N + B * H N ≤
      ∑ r ∈ Finset.range N, A * upperShellGauge n z r j.1 := by
    calc
      _ ≤ A * (∑ r ∈ Finset.range N, localCubeDerivNorm (n + 1) (ShellField.translate z (f r))) +
          B * ∑ r ∈ Finset.range N, localCubeSecondDerivNorm (n + 1) (ShellField.translate z (f r)) :=
        add_le_add (mul_le_mul_of_nonneg_left (hD N) hA) (mul_le_mul_of_nonneg_left (hH N) hB)
      _ ≤ _ := by
        simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib, upperShellGauge, mul_add, ← mul_assoc]
        exact Finset.sum_le_sum fun r _ => add_le_add_right
          (mul_le_mul_of_nonneg_right hAB (localCubeSecondDerivNorm_nonneg _ _)) _
  have hlimD := ShellField.matrixDerivativeNorm_continuous.continuousAt.tendsto.comp
    ((upperShellField_derivatives_tendstoLocallyUniformly hg j n z).1.tendstoLocallyUniformlyOn
      (s := Set.univ) |>.tendsto_at (Set.mem_univ x.1))
  have hlimH := ShellField.matrixSecondDerivativeNorm_continuous.continuousAt.tendsto.comp
    ((upperShellField_derivatives_tendstoLocallyUniformly hg j n z).2.tendstoLocallyUniformlyOn
      (s := Set.univ) |>.tendsto_at (Set.mem_univ y.1))
  have hlim := (ENNReal.Tendsto.const_mul
    (ENNReal.continuous_ofReal.continuousAt.tendsto.comp hlimD)
    (a := ENNReal.ofReal A) (Or.inr ENNReal.ofReal_ne_top)).add
    (ENNReal.Tendsto.const_mul (ENNReal.continuous_ofReal.continuousAt.tendsto.comp hlimH)
      (a := ENNReal.ofReal B) (Or.inr ENNReal.ofReal_ne_top))
  refine le_of_tendsto hlim (Eventually.of_forall fun N => ?_)
  change ENNReal.ofReal A * ENNReal.ofReal (D N) + ENNReal.ofReal B * ENNReal.ofReal (H N) ≤ _
  rw [← ENNReal.ofReal_mul hA, ← ENNReal.ofReal_mul hB]
  calc
    ENNReal.ofReal (A * D N) + ENNReal.ofReal (B * H N) =
        ENNReal.ofReal (A * D N + B * H N) := by
      exact (ENNReal.ofReal_add (mul_nonneg hA (ShellField.matrixDerivativeNorm_nonneg _))
        (mul_nonneg hB (ShellField.matrixSecondDerivativeNorm_nonneg _))).symm
    _ ≤ ENNReal.ofReal (∑ r ∈ Finset.range N, A * upperShellGauge n z r j.1) :=
      ENNReal.ofReal_le_ofReal (hDH N)
    _ ≤ _ := le_iSup (fun K : ℕ =>
      ENNReal.ofReal (∑ r ∈ Finset.range K, (3 : ℝ) ^ n * upperShellGauge n z r j.1)) N

end

end SpontaneousStochasticity.ABKHomogenization
