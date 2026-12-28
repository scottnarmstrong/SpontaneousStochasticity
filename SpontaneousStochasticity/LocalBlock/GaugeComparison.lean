module

public import SpontaneousStochasticity.Interfaces.Blocksetup
import SpontaneousStochasticity.Classical.CubeGeometry
import Algsuperdiff.Assumptions.ShellField.J2Observable
import Algsuperdiff.Section3.Provider.Stream.ShellDerivativeControl
import Algsuperdiff.Section3.Provider.Localization.AdjointInjection

/-! # Comparison of the load gauges with the upper-shell derivative gauge -/

public section

namespace SpontaneousStochasticity.LocalBlock

open MeasureTheory Homogenization
open Interfaces.Blocksetup Algsuperdiff.Frozen.Assumptions
open Algsuperdiff.Section3.Provider.Stream
open scoped ENNReal Matrix.Norms.Elementwise

private theorem localBlock_cube_derivative_sup {d : ℕ} (f : Vec d → ℝ)
    (hf : Continuous f) (hn : ∀ x, 0 ≤ f x) (z : Vec d) (r : ℝ) (hr : 0 < r) :
    let U := openCube z r
    0 ≤ (⨆ x : U, f x.1) ∧
      eLpNorm f ∞ (volume.restrict U) ≤ ENNReal.ofReal (⨆ x : U, f x.1) := by
  intro U
  have he : U = Metric.ball z (r / 2) := Classical.openCube_eq_supBall z hr
  have hc : IsCompact (closure U) := by
    dsimp only [U]
    rw [Classical.closure_openCube_eq_supClosedBall _ hr]
    exact isCompact_closedBall _ _
  obtain ⟨C, hC⟩ := hc.exists_bound_of_continuousOn hf.continuousOn
  have hb : BddAbove (Set.range fun x : U => f x.1) := by
    refine ⟨C, ?_⟩
    rintro _ ⟨x, rfl⟩
    exact (le_abs_self _).trans (hC x.1 (subset_closure x.2))
  have hz : z ∈ U := by rw [he]; exact Metric.mem_ball_self (half_pos hr)
  refine ⟨(hn z).trans (le_ciSup hb ⟨z, hz⟩), ?_⟩
  rw [eLpNorm_exponent_top]
  apply eLpNormEssSup_le_of_ae_bound
  filter_upwards [ae_restrict_mem (he ▸ measurableSet_ball)] with x hx
  rw [Real.norm_eq_abs, abs_of_nonneg (hn x)]
  · exact le_ciSup hb ⟨x, hx⟩
  · exact hf.aestronglyMeasurable

/-- The Hölder estimate uses the essential derivative suprema. They
are bounded by the full suprema in the upper-shell event, with exact
normalization by σ. -/
theorem localBlock_forcingGauge_le_derivativeSize {d : ℕ} (H : CoeffField d)
    (hH : ContDiff ℝ 2 H) (m j : ℤ) (hm : m ≤ j) (z : Vec d) {σ : ℝ}
    (hs : 0 < σ) :
    forcingHolderGauge m σ (openCube z ((3 : ℝ) ^ j)) H ≤
      ENNReal.ofReal (Blocks.blockDerivativeSize j z (σ⁻¹ • H)) := by
  let U := openCube z ((3 : ℝ) ^ j)
  let F (x : Vec d) := ShellField.matrixDerivativeNorm (fderiv ℝ H x)
  let G (x : Vec d) := ShellField.matrixSecondDerivativeNorm (fderiv ℝ (fderiv ℝ H) x)
  let A := ⨆ x : U, F x.1
  let B := ⨆ x : U, G x.1
  have hu : 0 < (3 : ℝ) ^ j := by positivity
  obtain ⟨hA, hFa⟩ := localBlock_cube_derivative_sup F
    (ShellField.matrixDerivativeNorm_continuous.comp (hH.continuous_fderiv (by norm_num)))
    (fun _ => ShellField.matrixDerivativeNorm_nonneg _) z _ hu
  obtain ⟨hB, hGa⟩ := localBlock_cube_derivative_sup G
    (ShellField.matrixSecondDerivativeNorm_continuous.comp
      ((hH.fderiv_right (m := 1) (by norm_num)).continuous_fderiv (by norm_num)))
    (fun _ => ShellField.matrixSecondDerivativeNorm_nonneg _) z _ hu
  have hσ : 0 ≤ σ⁻¹ := inv_nonneg.mpr hs.le
  have h₁ : fderiv ℝ (σ⁻¹ • H) = σ⁻¹ • fderiv ℝ H := by
    funext x
    exact fderiv_const_smul ((hH.differentiable (by norm_num)) x) σ⁻¹
  have h₂ (x : Vec d) : fderiv ℝ (fderiv ℝ (σ⁻¹ • H)) x =
      σ⁻¹ • fderiv ℝ (fderiv ℝ H) x := by
    rw [h₁]
    exact fderiv_const_smul
      (((hH.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)) x) σ⁻¹
  have hd₁ (x : Vec d) : ShellField.matrixDerivativeNorm (fderiv ℝ (σ⁻¹ • H) x) =
      σ⁻¹ * F x := by
    rw [congrFun h₁ x]
    exact matrixDerivativeNorm_smul_of_nonneg hσ _
  have hd₂ (x : Vec d) : ShellField.matrixSecondDerivativeNorm (fderiv ℝ (fderiv ℝ (σ⁻¹ • H)) x) =
      σ⁻¹ * G x := by
    exact (congrArg ShellField.matrixSecondDerivativeNorm (h₂ x)).trans
      (matrixSecondDerivativeNorm_smul_of_nonneg hσ _)
  have hscale : Blocks.blockDerivativeSize j z (σ⁻¹ • H) =
      σ⁻¹ * ((3 : ℝ) ^ j * A + (3 : ℝ) ^ (2 * j) * B) := by
    unfold Blocks.blockDerivativeSize
    dsimp only
    simp_rw [hd₁, hd₂, ← Real.mul_iSup_of_nonneg hσ]
    dsimp only [A, B, U]
    ring
  change ENNReal.ofReal σ⁻¹ *
    (ENNReal.ofReal ((3 : ℝ) ^ m) * eLpNorm F ∞ (volume.restrict U) +
      ENNReal.ofReal ((3 : ℝ) ^ (2 * m)) * eLpNorm G ∞ (volume.restrict U)) ≤ _
  rw [hscale, ENNReal.ofReal_mul hσ, ENNReal.ofReal_add (by positivity) (by positivity),
    ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity)]
  refine mul_le_mul_right (add_le_add (mul_le_mul' ?_ hFa) (mul_le_mul' ?_ hGa)) _
  · exact ENNReal.ofReal_le_ofReal (zpow_le_zpow_right₀ (by norm_num) hm)
  · exact ENNReal.ofReal_le_ofReal (zpow_le_zpow_right₀ (by norm_num) (by omega))

/-- The derivative gauge in the recentered load has the same value for
the two skew signs. -/
theorem localBlock_forcingGauge_neg {d : ℕ} (H : CoeffField d)
    (m : ℤ) (σ : ℝ) (U : Set (Vec d)) :
    forcingHolderGauge m σ U (-H) = forcingHolderGauge m σ U H := by
  have h₁ : fderiv ℝ (-H) = -fderiv ℝ H := funext fun _ => fderiv_neg
  have h₂ (x : Vec d) : fderiv ℝ (fderiv ℝ (-H)) x = -fderiv ℝ (fderiv ℝ H) x := by
    rw [h₁]
    exact fderiv_neg
  have hd₁ (x : Vec d) : ShellField.matrixDerivativeNorm (fderiv ℝ (-H) x) =
      ShellField.matrixDerivativeNorm (fderiv ℝ H x) := by
    rw [congrFun h₁ x]
    exact ShellField.matrixDerivativeNorm_neg _
  have hd₂ (x : Vec d) : ShellField.matrixSecondDerivativeNorm (fderiv ℝ (fderiv ℝ (-H)) x) =
      ShellField.matrixSecondDerivativeNorm (fderiv ℝ (fderiv ℝ H) x) := by
    exact (congrArg ShellField.matrixSecondDerivativeNorm (h₂ x)).trans
      (Algsuperdiff.Section3.Provider.Localization.matrixSecondDerivativeNorm_neg _)
  simp only [forcingHolderGauge, hd₁, hd₂]

end SpontaneousStochasticity.LocalBlock
