module

public import SpontaneousStochasticity.Interfaces.Fixed
import SpontaneousStochasticity.Fixed.CutoffAdmission
import SpontaneousStochasticity.Fixed.EllipticityMoment
import SpontaneousStochasticity.Defect.FieldGauges
import SpontaneousStochasticity.Defect.Transpose

/-! # The ellipticity moment one scale above the cutoff -/

public section

namespace SpontaneousStochasticity.Deductions.Slopes

open Algsuperdiff.Frozen.Assumptions (ShellField)
open Homogenization MeasureTheory Grad Blocks CoarseObservables Fixed
open scoped ENNReal

private theorem fixed_cutoff_ellipticity_signed {d : ℕ} [NeZero d] {γ cstar : ℝ}
    {P : ProbabilityMeasure (ShellSequence d)} (hP : ShellLaw d γ cstar P)
    (ν : {v : ℝ // 0 < v}) (r : ℤ) (C : ℝ) (adjoint : Bool)
    (hm : eLpNorm (fun ω => relativeCoarseEllipticity (originCube d (r + 1))
      (Defect.finiteRangeCoeffFamily (retainedShellSum_cutoff_isStationarySkewField hP r) ν ω)
      (1 / 32) (effectiveDiffusivity P hP r ν)) 16 P.toMeasure ≤ ENNReal.ofReal C) :
    let hκ := retainedShellSum_cutoff_isStationarySkewField hP r
    let s := effectiveDiffusivity P hP r ν
    let Q := originCube d (r + 1)
    let a (ω : ShellSequence d) := if adjoint then
      Defect.finiteRangeCoeffFamily (stationarySkewField_neg hκ) ν ω
      else Defect.finiteRangeCoeffFamily hκ ν ω
    let Y (ω : ShellSequence d) := relativeCoarseEllipticity Q (a ω) (1 / 4) s ^ (16 : ℕ)
    Integrable Y P.toMeasure ∧ (∫ ω, Y ω ∂P.toMeasure) ≤ (ENNReal.ofReal C).toReal ^ (16 : ℕ) := by
  intro hκ s Q a Y
  let f := Defect.finiteRangeCoeffFamily hκ ν
  have he (ω : ShellSequence d) (σ : ℝ) :
      relativeCoarseEllipticity Q (a ω) σ s = relativeCoarseEllipticity Q (f ω) σ s := by
    cases adjoint
    · rfl
    · exact (Defect.finiteCutoff_sample_gauges_neg hκ ν Q σ s ω).1
  change Integrable (fun ω => relativeCoarseEllipticity Q (a ω) (1 / 4) s ^ (16 : ℕ)) _ ∧
    (∫ ω, relativeCoarseEllipticity Q (a ω) (1 / 4) s ^ (16 : ℕ) ∂P.toMeasure) ≤ _
  simp_rw [he]
  exact fixed_ellipticity_moment_of_thirtySecond P.toMeasure Q f s C
    (Defect.finiteCutoff_ellipticity_aestronglyMeasurable hκ ν Q (by norm_num) s) hm

private theorem fixed_pure_cutoff_ellipticityAt (hdefect : Interfaces.Defect.fcDefectStmt)
    {d : ℕ} (hd : 2 ≤ d) (cstar : ℝ) (hcstar : 0 < cstar) :
    ∃ γ₀ C : ℝ, 0 < γ₀ ∧ γ₀ ≤ 1 / 32 ∧ 0 < C ∧
      ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
        ∀ (P : ProbabilityMeasure (ShellSequence d)) (hP : ShellLaw d γ cstar P)
          (ν : {v : ℝ // 0 < v}) (r : ℤ), Interfaces.Fixed.fixedCutoffEllipticityAt hP ν r C := by
  let : NeZero d := ⟨by omega⟩
  obtain ⟨A, hA, H⟩ := exists_fixed_cutoff_admission d cstar hcstar
  obtain ⟨c, α, C, Cp, nδ, Hdef⟩ := hdefect d A 4 hA (by norm_num)
  obtain ⟨hc, _, _, hCp, hdef⟩ := Hdef
  obtain ⟨γ₀, hg, hg', H⟩ := H c hc.1
  have h16 : 1 ≤ (16 : ℝ) := by norm_num
  refine ⟨γ₀, Cp 16 ^ (16 : ℕ), hg, hg', pow_pos (hCp 16 h16) _, ?_⟩
  intro γ hγ hsmall P hP ν r
  let hκ := retainedShellSum_cutoff_isStationarySkewField hP r
  let S := effectiveDiffusivity P hP r ν
  let Q := originCube d (r + 1)
  have hclass := (H γ hγ hsmall P hP ν r).1
  have he := retainedCutoff_shellEffectiveConductivity_eq hP r ν
  have hs : 0 < shellEffectiveConductivity (shellSkewCoeffLaw P ν hκ) := he.symm ▸ S.2
  have hS : (⟨shellEffectiveConductivity (shellSkewCoeffLaw P ν hκ), hs⟩ :
      {v : ℝ // 0 < v}) = S := Subtype.ext he
  have hz (ω : ShellSequence d) : ShellField.translateSequence (0 : Vec d) ω = ω := by
    funext k
    apply ShellField.ext
    intro x
    simp only [ShellField.translateSequence_apply, ShellField.translate_apply, add_zero]
  have hdec : Interfaces.Defect.fcDefectDecayAt P (fun ω x => retainedShellSum r ∅ ∅ ω x)
      ν r A 4 c α C 16 (Cp 16) := ((hdef γ cstar P hP _ ν r).1 16 h16).1
  have hm := (hdec hclass hκ hs (r + 1) (by omega) 0).2.1
  change eLpNorm (fun ω => relativeCoarseEllipticity Q
    (Defect.finiteRangeCoeffFamily hκ ν (ShellField.translateSequence 0 ω)) (1 / 32)
    ⟨shellEffectiveConductivity (shellSkewCoeffLaw P ν hκ), hs⟩) (ENNReal.ofReal 16) P.toMeasure ≤ _ at hm
  simp only [hS, hz, ENNReal.ofReal_ofNat] at hm
  intro adjoint
  have H := fixed_cutoff_ellipticity_signed hP ν r (Cp 16) adjoint hm
  simpa only [ENNReal.toReal_ofReal (hCp 16 h16).le] using H

/-- The order-sixteen relative ellipticity moment at exponent one quarter,
at the first scale above a pure cutoff of either orientation. -/
theorem fixedCutoffEllipticity (hdefect : Interfaces.Defect.fcDefectStmt) : Interfaces.Fixed.fixedCutoffEllipticityStmt := by
  intro d cstar hcstar
  by_cases hd : 2 ≤ d
  · exact fixed_pure_cutoff_ellipticityAt hdefect hd cstar hcstar
  · refine ⟨1 / 32, 1, by norm_num, le_rfl, zero_lt_one, ?_⟩
    intro γ _ _ P hP
    obtain ⟨h, _, _, _, _, _⟩ := hP
    exact (hd h.dimension).elim

end SpontaneousStochasticity.Deductions.Slopes
