module

public import SpontaneousStochasticity.Defect.Class
public import SpontaneousStochasticity.Blocks.Fields
import SpontaneousStochasticity.Composite.BlockEllipticity
import SpontaneousStochasticity.Composite.BlockMean
import SpontaneousStochasticity.Defect.ClassTranspose
import SpontaneousStochasticity.Defect.FieldGauges
import Mathlib.MeasureTheory.Function.LpSeminorm.SMul
import Homogenization.Book.Ch02.Theorems.MultiscaleEllipticity.Public

/-! # The finite-range class for the neutral block field -/

public section

namespace SpontaneousStochasticity.Fixed

open Algsuperdiff.Frozen.Assumptions (ShellField)
open Homogenization Homogenization.Book.Ch02 MeasureTheory Grad Blocks CoarseObservables
open scoped ENNReal

private theorem fixed_relative_ellipticity_reference_change {d : ℕ} [NeZero d]
    (Q : TriadicCube d) (F : TriadicCoeffFamily d) {t : ℝ} (ht : 0 < t)
    (s S : {v : ℝ // 0 < v}) (hlo : (S : ℝ) / 2 ≤ s) (hhi : (s : ℝ) ≤ 2 * S) :
    0 ≤ relativeCoarseEllipticity Q F t s ∧
      relativeCoarseEllipticity Q F t s ≤ 2 * relativeCoarseEllipticity Q F t S := by
  have hB := LambdaSq_finite_nonneg Q F ht (by norm_num : (1 : ℝ) ≤ 1)
  have hS := inv_nonneg.mpr (lambdaSq_finite_nonneg Q F ht (by norm_num : (1 : ℝ) ≤ 1))
  have hi : (s : ℝ)⁻¹ ≤ 2 * (S : ℝ)⁻¹ := by
    rw [inv_eq_one_div, inv_eq_one_div, ← mul_div_assoc, mul_one]
    apply (div_le_div_iff₀ s.2 S.2).mpr
    linarith only [hlo]
  unfold relativeCoarseEllipticity
  constructor
  · exact add_nonneg (mul_nonneg (inv_nonneg.mpr s.2.le) hB) (mul_nonneg s.2.le hS)
  · rw [mul_add, ← mul_assoc, ← mul_assoc]
    exact add_le_add (mul_le_mul_of_nonneg_right hi hB) (mul_le_mul_of_nonneg_right hhi hS)

private theorem fixed_neutral_ellipticity_change {d : ℕ} [NeZero d] {γ cstar : ℝ}
    {P : ProbabilityMeasure (ShellSequence d)} (hP : ShellLaw d γ cstar P)
    (ν : {v : ℝ // 0 < v}) (m h h₀ : ℤ) (hh₀ : 0 ≤ h₀) (hh : h₀ ≤ h)
    (s : {v : ℝ // 0 < v}) (C p : ℝ)
    (hlo : ((effectiveDiffusivity P hP m ν : ℝ) / 2) ≤ s)
    (hhi : (s : ℝ) ≤ 2 * effectiveDiffusivity P hP m ν)
    (hZ : eLpNorm (fun ω => relativeCoarseEllipticity (originCube d (m + h))
      (Composite.composite_neutralBlockFamily ν m h h₀ ω) (1 / 64) (effectiveDiffusivity P hP m ν))
      (ENNReal.ofReal p) P.toMeasure ≤ ENNReal.ofReal (C * p ^ (4 : ℝ))) :
    let hκ := Composite.composite_band_isStationarySkewField hP m (m + h₀) (m + h)
      (by omega) (by omega) false
    eLpNorm (fun ω => relativeCoarseEllipticity (originCube d (m + h))
      (Defect.finiteRangeCoeffFamily hκ ν ω) (1 / 64) s) (ENNReal.ofReal p) P.toMeasure ≤
      ENNReal.ofReal ((2 * C) * p ^ (4 : ℝ)) := by
  intro hκ
  let Q := originCube d (m + h)
  let F := Defect.finiteRangeCoeffFamily hκ ν
  let S := effectiveDiffusivity P hP m ν
  let Z ω := relativeCoarseEllipticity Q (F ω) (1 / 64) S
  let Y ω := relativeCoarseEllipticity Q (F ω) (1 / 64) s
  have hm := Defect.finiteCutoff_ellipticity_aestronglyMeasurable hκ ν Q (by norm_num : (0 : ℝ) < 1 / 64) s
  have he (ω : ShellSequence d) : Z ω = relativeCoarseEllipticity Q
      (Composite.composite_neutralBlockFamily ν m h h₀ ω) (1 / 64) S := by
    have hF : TriadicCoeffFamily.AEEq (F ω) (Composite.composite_neutralBlockFamily ν m h h₀ ω) :=
      fun _ => Filter.EventuallyEq.rfl
    unfold Z relativeCoarseEllipticity
    rw [LambdaSq_eq_ofAEEq hF, lambdaSq_eq_ofAEEq hF]
  change eLpNorm Y _ _ ≤ _
  calc
    _ ≤ eLpNorm ((2 : ℝ) • Z) (ENNReal.ofReal p) P.toMeasure := by
      apply eLpNorm_mono_real hm
      intro ω
      obtain ⟨h₀, hle⟩ := fixed_relative_ellipticity_reference_change Q (F ω)
        (by norm_num : (0 : ℝ) < 1 / 64) s S hlo hhi
      rw [Real.norm_of_nonneg h₀]
      exact hle
    _ = ENNReal.ofReal 2 * eLpNorm Z (ENNReal.ofReal p) P.toMeasure := by
      rw [eLpNorm_const_smul, Real.enorm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    _ ≤ _ := by
      have hZ' := (eLpNorm_congr_ae (Filter.Eventually.of_forall he)).trans_le hZ
      rw [mul_assoc, ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]
      exact mul_le_mul_right hZ' _

/-- At the neutral block the reference is comparable to the base cutoff.
The finite-range moment envelope is chosen independently of the defect
threshold, then the disorder is decreased to attain that threshold. -/
theorem exists_fixed_neutral_admission {d : ℕ} (hd : 2 ≤ d) [NeZero d]
    (cstar : ℝ) (hcstar : 0 < cstar) :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ c : ℝ, 0 < c → ∃ γ₀ : ℝ, 0 < γ₀ ∧ γ₀ ≤ 1 / 32 ∧
      ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
      ∀ (P : ProbabilityMeasure (ShellSequence d)) (_hP : ShellLaw d γ cstar P)
        (ν : {v : ℝ // 0 < v}) (m : ℤ) (c₁ : ℝ), 0 < c₁ → c₁ ≤ 1 →
        let h := blockWidth c₁ γ
        4 ≤ h → ∀ h₀ : ℤ, 1 ≤ h₀ → 4 * h₀ ≤ h →
          let κ := fun ω x => retainedShellSum (m + h) (Finset.Ioc m (m + h₀)) ∅ ω x
          Defect.IsFixedCutoffClass P κ ν (m + h) A 4 c ∧
            Defect.IsFixedCutoffClass P (fun ω x => -κ ω x) ν (m + h) A 4 c := by
  obtain ⟨γ₁, B, hγ₁, hγ₁', _, hE⟩ := Composite.composite_block_ellipticity_moments hd cstar hcstar
  obtain ⟨γ₂, C, hγ₂, _, hC, hJ⟩ := Composite.composite_block_mean_defect_and_conductivity hd cstar hcstar
  refine ⟨max 1 (2 * B), le_max_left _ _, ?_⟩
  intro c hc
  let γ₀ := min (min γ₁ γ₂) ((c / C) ^ (2 : ℕ))
  refine ⟨γ₀, lt_min (lt_min hγ₁ hγ₂) (pow_pos (div_pos hc hC) 2),
    ((min_le_left _ _).trans (min_le_left _ _)).trans hγ₁', ?_⟩
  intro γ hγ hγ₀ P hP ν m c₁ hc₁ hc₁' h hh h₀ hh₀ hh₀₄ κ
  let e : Vec d := Pi.single 0 1
  have he : vecNormSq e = 1 := by simp [vecNormSq, e, vecDot_single_left]
  let hκ := Composite.composite_band_isStationarySkewField hP m (m + h₀) (m + h) (by omega) (by omega) false
  let μ := shellSkewCoeffLaw P ν hκ
  let S := effectiveDiffusivity P hP m ν
  obtain ⟨_, hlo, hhi, hmean, _, _, _, _⟩ :=
    hJ γ hγ (hγ₀.trans ((min_le_left _ _).trans (min_le_right _ _))) P hP ν m c₁ hc₁ hc₁'
      hh h₀ hh₀ hh₀₄ e he
  have hs : 0 < shellEffectiveConductivity μ := (half_pos S.2).trans_le hlo
  let s : {v : ℝ // 0 < v} := ⟨shellEffectiveConductivity μ, hs⟩
  have hroot : Real.sqrt γ ≤ c / C :=
    (Real.sqrt_le_sqrt (hγ₀.trans (min_le_right _ _))).trans_eq (Real.sqrt_sq (div_nonneg hc.le hC.le))
  have hJr : shellMeanDefect μ (m + h) ≤ c := by
    refine hmean.trans ?_
    calc
      C * c₁ * Real.sqrt γ ≤ C * Real.sqrt γ :=
        mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hC.le hc₁') (Real.sqrt_nonneg _)
      _ ≤ C * (c / C) := mul_le_mul_of_nonneg_left hroot hC.le
      _ = c := mul_div_cancel₀ _ hC.ne'
  have hclass : Defect.IsFixedCutoffClass P κ ν (m + h) (max 1 (2 * B)) 4 c := by
    refine ⟨hκ, ⟨hs, Defect.finiteCutoff_ellipticity_aestronglyMeasurable hκ ν _ (by norm_num) s, ?_⟩, hJr⟩
    intro p hp
    have hb := (hE γ hγ (hγ₀.trans ((min_le_left _ _).trans (min_le_left _ _))) P hP ν m c₁ hc₁ hc₁'
      hh h₀ hh₀ hh₀₄ 0 false p hp).1
    have hz (ω : ShellSequence d) : ShellField.translateSequence (0 : Vec d) ω = ω := by
      funext k
      apply ShellField.ext
      intro x
      simp only [ShellField.translateSequence_apply, ShellField.translate_apply, add_zero]
    change eLpNorm (fun ω => relativeCoarseEllipticity (originCube d (m + h))
      (Composite.composite_neutralBlockFamily ν m h h₀ (ShellField.translateSequence 0 ω)) (1 / 64) S)
      (ENNReal.ofReal p) P.toMeasure ≤ ENNReal.ofReal (B * p ^ (4 : ℕ)) at hb
    simp only [hz, ← Real.rpow_natCast, Nat.cast_ofNat] at hb
    have hp₄ : 0 ≤ p ^ (4 : ℝ) := Real.rpow_nonneg (by linarith only [hp]) _
    exact (fixed_neutral_ellipticity_change hP ν m h h₀ (by omega) (by omega) s B p hlo hhi hb).trans
      (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_max_right _ _) hp₄))
  exact ⟨hclass, Defect.finiteCutoff_class_neg.mpr hclass⟩

end SpontaneousStochasticity.Fixed
