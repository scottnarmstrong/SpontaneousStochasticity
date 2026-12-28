module

public import SpontaneousStochasticity.Grad.CutoffConductivity
public import SpontaneousStochasticity.Grad.AnnealedAdjoint
public import SpontaneousStochasticity.Blocks.Fields
public import Homogenization.CoarseGraining.Definitions

/-! # Reference scalars for the fixed-cutoff descent -/

public section

namespace SpontaneousStochasticity.Fixed

open Homogenization MeasureTheory Blocks Grad

/-- The diffusivity is the reference for either orientation of a pure cutoff. -/
theorem fixed_cutoff_reference_eq {d : ℕ} {γ cstar : ℝ} {P : ProbabilityMeasure (ShellSequence d)}
    (hP : ShellLaw d γ cstar P) (m : ℤ) (ν : {v : ℝ // 0 < v}) :
    let hκ := retainedShellSum_cutoff_isStationarySkewField hP m
    shellEffectiveConductivity (shellSkewCoeffLaw P ν.1 hκ) = effectiveDiffusivity P hP m ν ∧
      shellEffectiveConductivity (shellSkewCoeffLaw P ν.1 (stationarySkewField_neg hκ)) =
        effectiveDiffusivity P hP m ν := by
  intro hκ
  have he := retainedCutoff_shellEffectiveConductivity_eq hP m ν
  exact ⟨he, (congrArg shellEffectiveConductivity (shellSkewCoeffLaw_neg_eq ν.1 hκ)).trans he⟩

/-- Scalar setup for the neutral and restored block fields.
The explicit hypothesis states the block field bounds, including the
mean-response clause. The coefficient law supplies the transpose
equalities. -/
theorem fixed_block_references_cond
    (hblock :
      ∀ (d : ℕ) (cstar : ℝ), 0 < cstar →
        ∃ γ₀ C : ℝ, 0 < γ₀ ∧ 8 * γ₀ ≤ 1 / 512 ∧ 0 < C ∧
          ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ → ∀ (P : ProbabilityMeasure (ShellSequence d))
            (hP : ShellLaw d γ cstar P) (ν : {v : ℝ // 0 < v}) (m : ℤ) (c₁ : ℝ),
            0 < c₁ → c₁ ≤ 1 →
            let h := blockWidth c₁ γ
            4 ≤ h → ∀ h₀ : ℤ, 1 ≤ h₀ → 4 * h₀ ≤ h →
            let I := Finset.Ioc m (m + h₀)
            let ρ := Real.sqrt (d : ℝ) * (3 : ℝ) ^ (m + h)
            ∃ (hκ : IsStationarySkewField P (fun ω x => retainedShellSum (m + h) I ∅ ω x) ρ)
              (hMinus : IsStationarySkewField P (fun ω x => retainedShellSum (m + h) ∅ I ω x) ρ),
            let μ := shellSkewCoeffLaw P ν.1 hκ
            let s := (effectiveDiffusivity P hP m ν : ℝ)
            let S := (effectiveDiffusivity P hP (m + h) ν : ℝ)
            (∀ (e z : Vec d), vecNormSq e = 1 → ∀ n : ℤ, m ≤ n →
              let J := fun a : RegCoeffField d => ResponseJ (openCube z ((3 : ℝ) ^ n))
                ((Real.sqrt s)⁻¹ • e) (Real.sqrt s • e) a.toFun
              Integrable J μ ∧ (∫ a, J a ∂μ) ≤ C * c₁ * Real.sqrt γ) ∧
            s / 2 ≤ shellEffectiveConductivity μ ∧ shellEffectiveConductivity μ ≤ 2 * s ∧
            shellMeanDefect μ (m + h) ≤ C * c₁ * Real.sqrt γ ∧
            shellEffectiveConductivity
              (shellSkewCoeffLaw P ν.1 (retainedShellSum_cutoff_isStationarySkewField hP (m + h))) = S ∧
            shellEffectiveConductivity (shellSkewCoeffLaw P ν.1 hMinus) = S ∧
            s / 2 ≤ S ∧ S ≤ 2 * s) :
    ∀ (d : ℕ) (cstar : ℝ), 0 < cstar →
      ∃ γ₀ : ℝ, 0 < γ₀ ∧ 8 * γ₀ ≤ 1 / 512 ∧
        ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ → ∀ (P : ProbabilityMeasure (ShellSequence d))
          (hP : ShellLaw d γ cstar P) (ν : {v : ℝ // 0 < v}) (m : ℤ) (c₁ : ℝ),
          0 < c₁ → c₁ ≤ 1 →
          let h := blockWidth c₁ γ
          4 ≤ h → ∀ h₀ : ℤ, 1 ≤ h₀ → 4 * h₀ ≤ h →
          let I := Finset.Ioc m (m + h₀)
          let ρ := Real.sqrt (d : ℝ) * (3 : ℝ) ^ (m + h)
          ∃ (hκ : IsStationarySkewField P (fun ω x => retainedShellSum (m + h) I ∅ ω x) ρ)
            (hMinus : IsStationarySkewField P (fun ω x => retainedShellSum (m + h) ∅ I ω x) ρ),
            let s := (effectiveDiffusivity P hP m ν : ℝ)
            let S := (effectiveDiffusivity P hP (m + h) ν : ℝ)
            let sNeutral := shellEffectiveConductivity (shellSkewCoeffLaw P ν.1 hκ)
            s / 2 ≤ sNeutral ∧ sNeutral ≤ 2 * s ∧
            shellEffectiveConductivity (shellSkewCoeffLaw P ν.1 (stationarySkewField_neg hκ)) = sNeutral ∧
            shellEffectiveConductivity (shellSkewCoeffLaw P ν.1 hMinus) = S ∧
            shellEffectiveConductivity
              (shellSkewCoeffLaw P ν.1 (stationarySkewField_neg hMinus)) = S ∧
            shellEffectiveConductivity
              (shellSkewCoeffLaw P ν.1 (retainedShellSum_cutoff_isStationarySkewField hP (m + h))) = S ∧
            s / 2 ≤ S ∧ S ≤ 2 * s := by
  intro d cstar hc
  obtain ⟨γ₀, _, hγ₀, hγ₀', _, h⟩ := hblock d cstar hc
  refine ⟨γ₀, hγ₀, hγ₀', ?_⟩
  intro γ hγ hγ' P hP ν m c₁ hc₁ hc₁' b hb h₀ hh₀ hh₀'
  obtain ⟨hκ, hMinus, _, hlo, hhi, _, hplus, hminus, hSlo, hShi⟩ :=
    h γ hγ hγ' P hP ν m c₁ hc₁ hc₁' hb h₀ hh₀ hh₀'
  refine ⟨hκ, hMinus, hlo, hhi, ?_, hminus, ?_, hplus, hSlo, hShi⟩
  · rw [shellSkewCoeffLaw_neg_eq]
  · rw [shellSkewCoeffLaw_neg_eq]
    exact hminus

end SpontaneousStochasticity.Fixed
