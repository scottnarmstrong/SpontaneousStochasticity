module

public import SpontaneousStochasticity.ABKHomogenization.UpperShellSize
public import SpontaneousStochasticity.Statements.Defs.ShellLaw
import SpontaneousStochasticity.ABKHomogenization.UpperShellMoments
import SpontaneousStochasticity.ABKHomogenization.Size
import Homogenization.Book.Ch02.Theorems.HomogenizationError.Translation

/-! # Upper-shell derivative budget on a translated cell -/

public section

namespace SpontaneousStochasticity.Cellprob

open Algsuperdiff.Frozen.Assumptions Homogenization MeasureTheory
open ABKHomogenization
open scoped ENNReal

/-- The sum of the two scaled essential suprema on the cell of side `3^m`. -/
@[expose] noncomputable def cellUpperShellBudget {d : ℕ} {gamma : ℝ}
    (j : OmegaReg d gamma) (m : ℤ) (z : Vec d) : ℝ≥0∞ :=
  let U := openCube z ((3 : ℝ) ^ m)
  let D := fderiv ℝ (upperShellField j m z)
  let H := fderiv ℝ D
  ENNReal.ofReal ((3 : ℝ) ^ m) *
      eLpNorm (fun x => ShellField.matrixDerivativeNorm (D x)) ⊤ (volume.restrict U) +
    ENNReal.ofReal ((3 : ℝ) ^ (2 * m : ℤ)) *
      eLpNorm (fun x => ShellField.matrixSecondDerivativeNorm (H x)) ⊤ (volume.restrict U)

/-- The landed budget is taken on the parent-sized observation window. -/
theorem cellUpperShellBudget_le_upperShellSize {d : ℕ} {gamma : ℝ}
    (hg : gamma < 1) (j : OmegaReg d gamma) (m : ℤ) (z : Vec d) :
    cellUpperShellBudget j m z ≤ upperShellSize j m z := by
  have h : openCube z ((3 : ℝ) ^ m) ⊆ openCube z ((3 : ℝ) ^ (m + 1)) := by
    intro x hx
    have hr : (3 : ℝ) ^ m ≤ (3 : ℝ) ^ (m + 1) :=
      zpow_le_zpow_right₀ (by norm_num) (by omega)
    intro i hi
    have hxi := hx i hi
    exact ⟨lt_of_le_of_lt (by linarith only [hr]) hxi.1,
      lt_of_lt_of_le hxi.2 (by linarith only [hr])⟩
  have hm := Measure.restrict_mono (μ := (volume : Measure (Vec d))) h le_rfl
  rw [upperShellSize_eq_eLpNorm hg]
  exact add_le_add (mul_le_mul_right (eLpNorm_mono_measure _ hm) _)
    (mul_le_mul_right (eLpNorm_mono_measure _ hm) _)

/-- The `Lᵖ` norm of the cell budget grows at most like `3^(γm)`, uniformly
in the center and scale. The moment constant is chosen before the shell law. -/
theorem cellUpperShellBudget_moment (d : ℕ) (cstar : ℝ) (hcstar : 0 < cstar) :
    ∃ gamma0 : ℝ, 0 < gamma0 ∧ gamma0 ≤ 1 / 32 ∧
      ∀ gamma : ℝ, 0 < gamma → gamma ≤ gamma0 →
        ∀ p : ℝ, 1 ≤ p → ∃ C : ℝ, 0 < C ∧
          ∀ (P : ProbabilityMeasure (ShellSequence d)), ShellLaw d gamma cstar P →
            ∀ (m : ℤ) (z : Vec d),
              (∫⁻ j : OmegaReg d gamma, cellUpperShellBudget j m z ^ p
                ∂Measure.comap Subtype.val P.toMeasure) ^ p⁻¹ ≤
                ENNReal.ofReal (C * (3 : ℝ) ^ (gamma * (m : ℝ))) := by
  obtain ⟨g₁, K, hg₁, hg₁small, hK, hmoment⟩ := upperShellSize_normalized_moment d cstar hcstar
  obtain ⟨g₂, hg₂, _, hsize⟩ := effectiveDiffusivity_size d cstar hcstar
  refine ⟨min g₁ g₂, lt_min hg₁ hg₂, (min_le_left _ _).trans hg₁small, ?_⟩
  intro gamma hg hgamma p hp
  let D := Real.sqrt (cstar / gamma)
  have hD : 0 < D := Real.sqrt_pos.mpr (div_pos hcstar hg)
  let C := K * Real.sqrt (p * gamma) * (4 * D)
  refine ⟨C, by dsimp [C]; positivity, ?_⟩
  intro P hP m z
  let r := (3 : ℝ) ^ (gamma * (m : ℝ))
  have hr : 0 < r := Real.rpow_pos_of_pos (by norm_num) _
  let nu : {v : ℝ // 0 < v} := ⟨D * r, mul_pos hD hr⟩
  let σ := (effectiveDiffusivity P hP m nu : ℝ)
  have hσ : 0 < σ := (effectiveDiffusivity P hP m nu).2
  have hprof : cstar * gamma⁻¹ * (3 : ℝ) ^ (2 * gamma * (m : ℝ)) = nu.1 ^ 2 := by
    have hDsq : D ^ 2 = cstar / gamma := Real.sq_sqrt (div_nonneg hcstar.le hg.le)
    have hrsq : (3 : ℝ) ^ (2 * gamma * (m : ℝ)) = r ^ (2 : ℕ) := by
      rw [show 2 * gamma * (m : ℝ) = (gamma * (m : ℝ)) * 2 by ring,
        Real.rpow_mul (by norm_num), Real.rpow_two]
    change _ = (D * r) ^ 2
    rw [hrsq, mul_pow, hDsq, div_eq_mul_inv]
  have hσle : σ ≤ (4 * D) * r := by
    have hratio := (hsize gamma hg (hgamma.trans (min_le_right _ _)) P hP m nu).1.2
    rw [hprof] at hratio
    have hsqrt : Real.sqrt (nu.1 ^ 2 + nu.1 ^ 2) ≤ 2 * nu.1 := by
      apply (Real.sqrt_le_iff).2 ⟨by positivity, ?_⟩
      nlinarith only [sq_nonneg nu.1]
    have hpos : 0 < Real.sqrt (nu.1 ^ 2 + nu.1 ^ 2) :=
      Real.sqrt_pos.mpr (add_pos_of_pos_of_nonneg (sq_pos_of_pos nu.2) (sq_nonneg _))
    exact ((div_le_iff₀ hpos).1 hratio).trans
      ((mul_le_mul_of_nonneg_left hsqrt (by norm_num)).trans_eq (by
        change 2 * (2 * (D * r)) = _
        ring))
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have hip : 0 ≤ p⁻¹ := inv_nonneg.mpr hp0.le
  let mu : Measure (OmegaReg d gamma) := Measure.comap Subtype.val P.toMeasure
  have hraw := hmoment gamma hg (hgamma.trans (min_le_left _ _)) P hP m z nu p hp
  change (∫⁻ j, (upperShellSize j m z * ENNReal.ofReal σ⁻¹) ^ p ∂mu) ^ p⁻¹ ≤ _ at hraw
  have hrew (j : OmegaReg d gamma) :
      upperShellSize j m z =
        (upperShellSize j m z * ENNReal.ofReal σ⁻¹) * ENNReal.ofReal σ := by
    rw [ENNReal.ofReal_inv_of_pos hσ, mul_assoc,
      ENNReal.inv_mul_cancel (ne_of_gt (ENNReal.ofReal_pos.mpr hσ))
        ENNReal.ofReal_ne_top, mul_one]
  have he :
      (∫⁻ j, upperShellSize j m z ^ p ∂mu) ^ p⁻¹ =
        (∫⁻ j, (upperShellSize j m z * ENNReal.ofReal σ⁻¹) ^ p ∂mu) ^ p⁻¹ *
          ENNReal.ofReal σ := by
    have hpoint (j : OmegaReg d gamma) : upperShellSize j m z ^ p =
        (upperShellSize j m z * ENNReal.ofReal σ⁻¹) ^ p * ENNReal.ofReal σ ^ p := by
      exact (congrArg (fun b : ℝ≥0∞ => b ^ p) (hrew j)).trans
        (ENNReal.mul_rpow_of_nonneg _ _ hp0.le)
    rw [lintegral_congr hpoint]
    rw [lintegral_mul_const' _ _ (ENNReal.rpow_ne_top_of_nonneg hp0.le ENNReal.ofReal_ne_top),
      ENNReal.mul_rpow_of_nonneg _ _ hip, ENNReal.rpow_rpow_inv hp0.ne']
  change (∫⁻ j, cellUpperShellBudget j m z ^ p ∂mu) ^ p⁻¹ ≤ _
  calc
    _ ≤ (∫⁻ j, upperShellSize j m z ^ p ∂mu) ^ p⁻¹ :=
      ENNReal.rpow_le_rpow (lintegral_mono fun j =>
        ENNReal.rpow_le_rpow (cellUpperShellBudget_le_upperShellSize
          (hgamma.trans_lt ((min_le_left _ _).trans_lt (hg₁small.trans_lt (by norm_num)))) j m z)
          hp0.le) hip
    _ ≤ ENNReal.ofReal (K * Real.sqrt (p * gamma)) * ENNReal.ofReal σ :=
      he.trans_le (mul_le_mul_left hraw _)
    _ ≤ ENNReal.ofReal (C * r) := by
      rw [← ENNReal.ofReal_mul' hσ.le]
      dsimp only [C]
      rw [mul_assoc (K * Real.sqrt (p * gamma))]
      exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hσle (by positivity))

end SpontaneousStochasticity.Cellprob
