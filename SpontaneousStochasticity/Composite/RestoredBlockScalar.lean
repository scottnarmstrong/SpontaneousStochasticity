module

public import SpontaneousStochasticity.Composite.BlockClass
public import SpontaneousStochasticity.Grad.EffectiveConductivity
public import SpontaneousStochasticity.Blocks.ClassMembership
public import SpontaneousStochasticity.Blocks.Fields
import SpontaneousStochasticity.Composite.ScalarComparison
import SpontaneousStochasticity.Grad.CutoffConductivity

/-! # The effective scalar of the two restored block fields -/

public section

namespace SpontaneousStochasticity.Composite

open Homogenization MeasureTheory SpontaneousStochasticity.Grad SpontaneousStochasticity.Blocks

private theorem restored_width_bound {c₁ γ : ℝ} (hc₁ : c₁ ≤ 1) (hγ : 0 < γ) :
    γ * (blockWidth c₁ γ : ℝ) ≤ Real.sqrt γ := by
  have hh : (blockWidth c₁ γ : ℝ) ≤ c₁ * (Real.sqrt γ)⁻¹ := Int.floor_le _
  have hs := Real.sqrt_pos.2 hγ
  calc
    _ ≤ γ * (c₁ * (Real.sqrt γ)⁻¹) := mul_le_mul_of_nonneg_left hh hγ.le
    _ ≤ γ * (1 * (Real.sqrt γ)⁻¹) := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right hc₁ (inv_nonneg.mpr hs.le)) hγ.le
    _ = _ := by
      rw [one_mul]
      calc
        γ * (Real.sqrt γ)⁻¹ = (Real.sqrt γ) ^ 2 * (Real.sqrt γ)⁻¹ := by
          rw [Real.sq_sqrt hγ.le]
        _ = _ := by rw [sq, mul_assoc, mul_inv_cancel₀ hs.ne', mul_one]

private theorem restored_exp_bound {γ c₁ : ℝ} (hγ : 0 < γ) (hγ₁ : γ ≤ 1 / 4096) (hc₁ : c₁ ≤ 1) :
    (3 : ℝ) ^ (γ * (blockWidth c₁ γ : ℝ)) ≤ 6 / 5 := by
  have hroot : Real.sqrt γ ≤ 1 / 64 := by
    refine (Real.sqrt_le_sqrt hγ₁).trans_eq ?_
    rw [show (1 / 4096 : ℝ) = (1 / 64 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have he : (3 : ℝ) ^ (1 / 64 : ℝ) ≤ 6 / 5 := by
    rw [show (1 / 64 : ℝ) = (64 : ℝ)⁻¹ by norm_num,
      Real.rpow_inv_le_iff_of_pos (by norm_num : (0 : ℝ) ≤ 3) (by norm_num : (0 : ℝ) ≤ 6 / 5)
        (by norm_num : (0 : ℝ) < 64)]
    change (3 : ℝ) ≤ (6 / 5 : ℝ) ^ ((64 : ℕ) : ℝ)
    rw [Real.rpow_natCast]
    exact (by norm_num : (3 : ℝ) ≤ (6 / 5 : ℝ) ^ (7 : ℕ)).trans
      (pow_le_pow_right₀ (by norm_num) (by norm_num : (7 : ℕ) ≤ 64))
  exact (Real.rpow_le_rpow_of_exponent_le (by norm_num) ((restored_width_bound hc₁ hγ).trans hroot)).trans he

/-- The positive and negative restorations have the same regular-field
coefficient law. -/
theorem restored_block_coeffLaw_eq {d : ℕ} {γ cstar : ℝ} {P : ProbabilityMeasure (ShellSequence d)}
    (hP : ShellLaw d γ cstar P) (m h h₀ : ℤ) (hh₀ : 0 ≤ h₀) (hh : h₀ ≤ h) (ν : ℝ) :
    let hp := retainedShellSum_cutoff_isStationarySkewField hP (m + h)
    let hn := composite_band_isStationarySkewField hP m (m + h₀) (m + h)
      (by omega) (by omega) true
    shellSkewCoeffLaw P ν hn = shellSkewCoeffLaw P ν hp := by
  intro hp hn
  let I := Finset.Ioc m (m + h₀)
  let ap := fun ω => skewRegCoeff ν (shellSkewContinuous hp.2.1 ω)
  let an := fun ω => skewRegCoeff ν (shellSkewContinuous hn.2.1 ω)
  have hT := blockReflect_measurePreserving hP I
  have hm : Measurable ap := (measurable_skewRegCoeff ν).comp (measurable_shellSkewContinuous hp)
  have he : an = ap ∘ blockReflect I := by
    funext ω
    apply RegCoeffField.ext
    intro x
    change ν • (1 : Mat d) + retainedShellSum (m + h) ∅ I ω x =
      ν • (1 : Mat d) + retainedShellSum (m + h) ∅ ∅ (blockReflect I ω) x
    rw [blockReflect_retainedShellSum]
  change Measure.map an P.toMeasure = Measure.map ap P.toMeasure
  rw [he, ← Measure.map_map hm hT.measurable, hT.map_eq]

/-- The two restored coefficients have the cutoff effective scalar at the
upper end of the block. -/
theorem restored_block_effectiveConductivity {d : ℕ} {γ cstar : ℝ} {P : ProbabilityMeasure (ShellSequence d)}
    (hP : ShellLaw d γ cstar P) (m h h₀ : ℤ) (hh₀ : 0 ≤ h₀) (hh : h₀ ≤ h)
    (ν : {v : ℝ // 0 < v}) :
    let hp := retainedShellSum_cutoff_isStationarySkewField hP (m + h)
    let hn := composite_band_isStationarySkewField hP m (m + h₀) (m + h)
      (by omega) (by omega) true
    let S := (effectiveDiffusivity P hP (m + h) ν : ℝ)
    shellEffectiveConductivity (shellSkewCoeffLaw P ν.1 hp) = S ∧
      shellEffectiveConductivity (shellSkewCoeffLaw P ν.1 hn) = S := by
  intro hp hn S
  have he : shellEffectiveConductivity (shellSkewCoeffLaw P ν.1 hp) = S :=
    retainedCutoff_shellEffectiveConductivity_eq hP (m + h) ν
  exact ⟨he, (congrArg shellEffectiveConductivity
    (restored_block_coeffLaw_eq hP m h h₀ hh₀ hh ν.1)).trans he⟩

/-- At the block width from the paper, the restored cutoff scalar lies in
the required interval about the scalar at the base cutoff. -/
theorem restored_block_scalar_bounds (d : ℕ) (cstar : ℝ) (hcstar : 0 < cstar) :
    ∃ γ₀ : ℝ, 0 < γ₀ ∧ 8 * γ₀ ≤ 1 / 512 ∧
      ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
        ∀ (P : ProbabilityMeasure (ShellSequence d)) (hP : ShellLaw d γ cstar P)
          (c₁ : ℝ) (m : ℤ) (ν : {v : ℝ // 0 < v}), c₁ ≤ 1 →
          let h := blockWidth c₁ γ
          4 ≤ h →
          let s := (effectiveDiffusivity P hP m ν : ℝ)
          let S := (effectiveDiffusivity P hP (m + h) ν : ℝ)
          s / 2 ≤ S ∧ S ≤ 2 * s := by
  obtain ⟨g₁, hg₁, _, hcomp⟩ := cutoff_effectiveDiffusivity_comparison d cstar hcstar
  let g := min g₁ (1 / 4096)
  have hg : g ≤ 1 / 4096 := min_le_right _ _
  refine ⟨g, lt_min hg₁ (by norm_num), ?_, ?_⟩
  · have hh := mul_le_mul_of_nonneg_left hg (by norm_num : (0 : ℝ) ≤ 8)
    linarith only [hh]
  · intro γ hγ hγg P hP c₁ m ν hc₁ h hh s S
    have hh₀ : 0 ≤ h := by omega
    obtain ⟨hlo, hhi⟩ := hcomp γ hγ (hγg.trans (min_le_left _ _)) P hP m ν h.toNat
    have hcast : (h.toNat : ℤ) = h := Int.toNat_of_nonneg hh₀
    have hcast' : (h.toNat : ℝ) = (h : ℝ) := by exact_mod_cast hcast
    rw [hcast] at hlo hhi
    rw [hcast'] at hhi
    change 3 / 5 * s ≤ S at hlo
    change S ≤ 5 / 3 * (3 : ℝ) ^ (γ * (h : ℝ)) * s at hhi
    have hs : 0 ≤ s := (effectiveDiffusivity P hP m ν).2.le
    have hexp := restored_exp_bound hγ (hγg.trans hg) hc₁
    refine ⟨by linarith only [hs, hlo], hhi.trans ?_⟩
    calc
      _ ≤ 5 / 3 * (6 / 5 : ℝ) * s :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hexp (by norm_num)) hs
      _ = _ := by norm_num

end SpontaneousStochasticity.Composite
