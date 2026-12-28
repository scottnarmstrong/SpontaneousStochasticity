module

public import SpontaneousStochasticity.Fixed.FieldScalars
import SpontaneousStochasticity.Composite.BlockMean

/-! # Reference scalars for the block fields in fixed-cutoff descent -/

public section

namespace SpontaneousStochasticity.Fixed

open Homogenization MeasureTheory Blocks Grad

/-- The neutral, restored and positive block reference conductivities, in
both orientations, at the common block scale. -/
theorem fixed_block_references :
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
  apply fixed_block_references_cond
  intro d cstar hcstar
  by_cases hd : 2 ≤ d
  · obtain ⟨γ₀, C, hγ₀, hγ₀', hC, hbound⟩ :=
      Composite.composite_block_mean_defect_and_conductivity hd cstar hcstar
    refine ⟨γ₀, C, hγ₀, hγ₀', hC, ?_⟩
    intro γ hγ hsmall P hP ν m c₁ hc₁ hc₁' h hh h₀ hh₀ hh₀' I ρ
    let : NeZero d := ⟨by omega⟩
    let e : Vec d := Pi.single 0 1
    have he : vecNormSq e = 1 := by simp [vecNormSq, e, vecDot_single_left]
    let hκ := Composite.composite_band_isStationarySkewField hP m (m + h₀) (m + h)
      (by omega) (by omega) false
    let hMinus := Composite.composite_band_isStationarySkewField hP m (m + h₀) (m + h)
      (by omega) (by omega) true
    obtain ⟨_, hlo, hhi, hJ, hpos, hneg, hSlo, hShi⟩ :=
      hbound γ hγ hsmall P hP ν m c₁ hc₁ hc₁' hh h₀ hh₀ hh₀' e he
    refine ⟨hκ, hMinus, ?_, hlo, hhi, hJ, hpos, hneg, hSlo, hShi⟩
    intro e' z he' n hn
    exact (hbound γ hγ hsmall P hP ν m c₁ hc₁ hc₁' hh h₀ hh₀ hh₀' e' he').1 z n hn
  · refine ⟨1 / 4096, 1, by norm_num, by norm_num, zero_lt_one, ?_⟩
    intro γ _ _ P hP
    obtain ⟨h, _, _, _, _, _⟩ := hP
    exact (hd h.dimension).elim

end SpontaneousStochasticity.Fixed
