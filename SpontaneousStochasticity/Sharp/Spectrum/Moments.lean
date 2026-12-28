module

public import SpontaneousStochasticity.Sharp.Spectrum.Measurability
import Algsuperdiff.Section5.Provider.PthMoment
import Algsuperdiff.Section3.Provider.Stream.ShellBounds
import Algsuperdiff.Section3.Provider.Stream.OriginConcentration
import SpontaneousStochasticity.Shell.SampleSpace

/-! # Uniform moments of shell observations -/

public section

namespace SpontaneousStochasticity.Sharp.Spectrum

open Homogenization Homogenization.Book.Ch02 MeasureTheory ProbabilityTheory
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3.Provider.Stream
open scoped ENNReal Matrix.Norms.Elementwise

noncomputable section

variable {d n : ℕ} {γ cstar : ℝ} {P : ProbabilityMeasure (ShellSequence d)}

/-- The Gaussian tail of the unit cube controls every positive integer moment. -/
theorem observable_moment (hP : ShellLaw d γ cstar P) (hn : 1 ≤ n) :
    Integrable (fun j => (ShellField.j2Observable d (j 0)) ^ n) P.toMeasure ∧
      (∫ j, (ShellField.j2Observable d (j 0)) ^ n ∂P.toMeasure) ≤ (12 * n : ℝ) ^ n := by
  obtain ⟨_, _, hJ2, _, _, _⟩ := hP
  let X : ShellSequence d → ℝ := fun j => ShellField.j2Observable d (j 0)
  have hX : Measurable X :=
    (ShellField.j2Observable_measurable d).comp ShellField.measurable_zeroShellMap
  have hX0 (j) : 0 ≤ X j := ShellField.j2Observable_nonneg _ _
  let Y : ShellSequence d → ℝ := fun j => X j / 2
  have hY : Measurable Y := hX.div_const 2
  have ht (s : ℝ) (hs : 0 < s) : P.toMeasure.real {j | s < Y j} ≤ 2 * Real.exp (-s) := by
    by_cases h : s < 1 / 2
    · have h₁ : P.toMeasure.real {j | s < Y j} ≤ 1 := by
        exact measureReal_le_one
      linarith [Real.add_one_le_exp (-s)]
    · have he : {j | s < Y j} = {j | 2 * s < X j} := by
        ext j
        change s < X j / 2 ↔ 2 * s < X j
        constructor <;> intro hj <;> linarith
      rw [he]
      have htail := hJ2.gaussian_tail (2 * s) (by linarith)
      have h₁ := ENNReal.toReal_mono (by simp : ENNReal.ofReal (Real.exp (-(2*s)^2)) ≠ ⊤) htail
      rw [ENNReal.toReal_ofReal (Real.exp_nonneg _)] at h₁
      change P.toMeasure.real {j | 2 * s < X j} ≤ _ at h₁
      have h₂ : Real.exp (-(2*s)^2) ≤ Real.exp (-s) := by
        apply Real.exp_le_exp.mpr
        nlinarith
      linarith [Real.exp_nonneg (-s)]
  obtain ⟨hi, hb⟩ := Algsuperdiff.Section5.Provider.integral_rpow_le_of_exp_tail
    P.toMeasure hY.aemeasurable (Filter.Eventually.of_forall fun j => div_nonneg (hX0 j) (by norm_num))
      ht (p := (n : ℝ)) (by exact_mod_cast hn)
  simp only [Real.rpow_natCast] at hi hb
  have he (j) : X j ^ n = (2 : ℝ) ^ n * Y j ^ n := by
    rw [← mul_pow]
    congr 1
    dsimp [Y]
    ring
  change Integrable (fun j => X j ^ n) _ ∧ (∫ j, X j ^ n ∂P.toMeasure) ≤ _
  simp_rw [he]
  refine ⟨hi.const_mul _, ?_⟩
  rw [integral_const_mul]
  calc
    _ ≤ (2 : ℝ)^n * (6 * n)^n :=
      mul_le_mul_of_nonneg_left hb (pow_nonneg (by norm_num) n)
    _ = _ := by rw [← mul_pow]; congr 1; ring

private theorem basis_vecNorm_le_one (i : Fin d) : vecNorm (basisVec i) ≤ 1 := by
  have hsq : vecNorm (basisVec i) ^ 2 = 1 := by
    rw [vecNorm_sq_eq_vecNormSq, vecNormSq_basisVec]
  nlinarith [vecNorm_nonneg (basisVec i)]

/-- Each column divergence is bounded by the first-derivative part of the
unit cube observable. -/
theorem abs_drift_le_observable (hd : 1 ≤ d) (j : ShellSequence d)
    {x : Vec d} (hx : x ∈ openCubeSet (originCube d 0)) (i : Fin d) :
    |drift j x i| ≤ (d : ℝ) * ShellField.j2Observable d (j 0) := by
  unfold drift
  rw [← Real.norm_eq_abs]
  calc
    _ ≤ ∑ a : Fin d, ‖(j 0).deriv x (basisVec a) a i‖ := norm_sum_le _ _
    _ ≤ ∑ _ : Fin d, ShellField.matrixDerivativeNorm ((j 0).deriv x) :=
      Finset.sum_le_sum fun a _ => (Real.norm_eq_abs _).trans_le
        ((abs_entry_le_matrixOperatorNorm _ a i).trans
          (ShellField.matrixOperatorNorm_apply_le_matrixDerivativeNorm
            _ _ (basis_vecNorm_le_one a)))
    _ = (d : ℝ) * ShellField.matrixDerivativeNorm ((j 0).deriv x) := by simp
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
      have h := matrixDerivativeNorm_deriv_le_unitCubeDerivNorm (j 0) hx
      have hb := unitCubeDerivNorm_add_unitCubeSecondDerivNorm_le_j2Observable hd (j 0)
      linarith [ShellField.unitCubeSecondDerivNorm_nonneg (j 0)]

/-- Stationarity and the unit cube tail give a uniform bound on the absolute
moments of the drift at every point. -/
theorem drift_moment (hP : ShellLaw d γ cstar P) (hd : 1 ≤ d) (hn : 1 ≤ n)
    (x : Vec d) (i : Fin d) :
    Integrable (fun j => |drift j x i| ^ n) P.toMeasure ∧
      (∫ j, |drift j x i| ^ n ∂P.toMeasure) ≤ ((d : ℝ) * (12 * n)) ^ n := by
  obtain ⟨hi, hb⟩ := observable_moment hP hn
  let f : ShellSequence d → ℝ := fun j => |drift j 0 i| ^ n
  have hf : Measurable f := (measurable_drift_fixed 0 i).abs.pow_const n
  have h0 : (0 : Vec d) ∈ openCubeSet (originCube d 0) :=
    zero_mem_openCubeSet_originCube 0
  have hdom (j : ShellSequence d) : f j ≤ (d : ℝ) ^ n * ShellField.j2Observable d (j 0) ^ n := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) (abs_drift_le_observable hd j h0 i) _
  have hfi : Integrable f P.toMeasure := (hi.const_mul ((d : ℝ) ^ n)).mono'
    hf.aestronglyMeasurable (Filter.Eventually.of_forall fun j => by
      rw [Real.norm_of_nonneg (pow_nonneg (abs_nonneg _) _)]
      exact hdom j)
  have hfb : (∫ j, f j ∂P.toMeasure) ≤ ((d : ℝ) * (12 * n)) ^ n := calc
    _ ≤ ∫ j, (d : ℝ) ^ n * ShellField.j2Observable d (j 0) ^ n ∂P.toMeasure :=
      integral_mono hfi (hi.const_mul _) hdom
    _ ≤ _ := by
      rw [integral_const_mul, mul_pow]
      exact mul_le_mul_of_nonneg_left hb (pow_nonneg (Nat.cast_nonneg _) _)
  have hm := Shell.measurePreserving_translate hP x
  have he : (fun j => |drift j x i| ^ n) = f ∘ ShellField.translateSequence x := by
    funext j
    simp only [f, Function.comp_apply, drift_translate, zero_add]
  rw [he]
  refine ⟨hm.integrable_comp_of_integrable hfi, ?_⟩
  change (∫ j, f (ShellField.translateSequence x j) ∂P.toMeasure) ≤ _
  rw [← integral_map hm.measurable.aemeasurable hf.stronglyMeasurable.aestronglyMeasurable, hm.map_eq]
  exact hfb

end
end SpontaneousStochasticity.Sharp.Spectrum
