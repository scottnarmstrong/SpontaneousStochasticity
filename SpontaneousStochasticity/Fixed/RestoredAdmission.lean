module

public import SpontaneousStochasticity.Defect.Class
import SpontaneousStochasticity.Composite.RestoredBlockScalar
import SpontaneousStochasticity.Composite.BlockReflection
import SpontaneousStochasticity.Defect.FieldGauges
import SpontaneousStochasticity.Defect.ClassTranspose
import Homogenization.Book.Ch02.Theorems.MultiscaleEllipticity.Public

/-! # The reflected restoration and the cutoff have the same class bounds -/

public section

namespace SpontaneousStochasticity.Fixed

open Homogenization Homogenization.Book.Ch02 MeasureTheory Grad Blocks CoarseObservables

/-- The reflected restoration of the low block inherits the admissibility
of the positive cutoff, with the same scalar reference and moments. -/
theorem fixed_restored_admission {d : ℕ} [NeZero d] {γ cstar : ℝ}
    {P : ProbabilityMeasure (ShellSequence d)} (hP : ShellLaw d γ cstar P)
    (ν : {v : ℝ // 0 < v}) (m h h₀ : ℤ) (hh₀ : 0 ≤ h₀) (hh : h₀ ≤ h)
    {A ι c : ℝ} (hclass : Defect.IsFixedCutoffClass P
      (fun ω x => retainedShellSum (m + h) ∅ ∅ ω x) ν (m + h) A ι c) :
    let κ := fun ω x => retainedShellSum (m + h) ∅ (Finset.Ioc m (m + h₀)) ω x
    Defect.IsFixedCutoffClass P κ ν (m + h) A ι c ∧
      Defect.IsFixedCutoffClass P (fun ω x => -κ ω x) ν (m + h) A ι c := by
  intro κ
  let r := m + h
  let I := Finset.Ioc m (m + h₀)
  let hp := retainedShellSum_cutoff_isStationarySkewField hP r
  let hn := Composite.composite_band_isStationarySkewField hP m (m + h₀) r (by omega) (by omega) true
  let μp := shellSkewCoeffLaw P ν hp
  let μn := shellSkewCoeffLaw P ν hn
  let S := effectiveDiffusivity P hP r ν
  have hμ : μn = μp := Composite.restored_block_coeffLaw_eq hP m h h₀ hh₀ hh ν.1
  have he : shellEffectiveConductivity μn = S :=
    (congrArg shellEffectiveConductivity hμ).trans (retainedCutoff_shellEffectiveConductivity_eq hP r ν)
  have hpos : 0 < shellEffectiveConductivity μn := he.symm ▸ S.2
  obtain ⟨⟨hMp, hpMom⟩, hmean⟩ := (Defect.retainedCutoff_mem_fixedCutoffClass_iff hP ν r A ι c).mp hclass
  let Zp ω := relativeCoarseEllipticity (originCube d r) (Defect.finiteRangeCoeffFamily hp ν ω) (1 / 64) S
  let Zn ω := relativeCoarseEllipticity (originCube d r) (Defect.finiteRangeCoeffFamily hn ν ω) (1 / 64) S
  have hz : Zn = Zp ∘ Composite.blockReflect I := by
    funext ω
    have hF : TriadicCoeffFamily.AEEq (Defect.finiteRangeCoeffFamily hn ν ω)
        (Defect.finiteRangeCoeffFamily hp ν (Composite.blockReflect I ω)) := by
      intro Q
      apply Filter.Eventually.of_forall
      intro x
      change ν.1 • (1 : Mat d) + retainedShellSum r ∅ I ω x =
        ν.1 • (1 : Mat d) + retainedShellSum r ∅ ∅ (Composite.blockReflect I ω) x
      rw [Composite.blockReflect_retainedShellSum]
    change Zn ω = Zp (Composite.blockReflect I ω)
    unfold Zn Zp relativeCoarseEllipticity
    rw [LambdaSq_eq_ofAEEq hF, lambdaSq_eq_ofAEEq hF]
  have hN : Defect.IsFixedCutoffClass P κ ν r A ι c := by
    refine ⟨hn, ⟨hpos, ?_⟩, ?_⟩
    · have hs : (⟨shellEffectiveConductivity μn, hpos⟩ : {v : ℝ // 0 < v}) = S := Subtype.ext he
      let F (σ : {v : ℝ // 0 < v}) ω := relativeCoarseEllipticity (originCube d r)
        (Defect.finiteRangeCoeffFamily hn ν ω) (1 / 64) σ
      change AEStronglyMeasurable (F ⟨shellEffectiveConductivity μn, hpos⟩) P.toMeasure ∧
        ∀ p : ℝ, 1 ≤ p → eLpNorm (F ⟨shellEffectiveConductivity μn, hpos⟩)
          (ENNReal.ofReal p) P.toMeasure ≤ ENNReal.ofReal (A * p ^ ι)
      rw [hs]
      change AEStronglyMeasurable Zn P.toMeasure ∧
        ∀ p : ℝ, 1 ≤ p → eLpNorm Zn (ENNReal.ofReal p) P.toMeasure ≤ ENNReal.ofReal (A * p ^ ι)
      rw [hz]
      have hT := Composite.blockReflect_measurePreserving hP I
      refine ⟨hMp.comp_measurePreserving hT, fun p hp' => ?_⟩
      rw [eLpNorm_comp_measurePreserving hMp hT]
      exact hpMom p hp'
    · change shellMeanDefect μn r ≤ c
      rw [hμ]
      exact hmean
  exact ⟨hN, Defect.finiteCutoff_class_neg.mpr hN⟩

end SpontaneousStochasticity.Fixed
