module

public import SpontaneousStochasticity.Interfaces.Defect
import SpontaneousStochasticity.Deductions.Defect.Decay
import SpontaneousStochasticity.Defect.ClassTranspose
import SpontaneousStochasticity.Grad.AnnealedAdjoint

/-! # Fixed-cutoff decay for finite-range fields and their transposes -/

public section

namespace SpontaneousStochasticity.Deductions.Defect

open Grad Homogenization MeasureTheory Filter
open scoped ENNReal

/-- Proposition 4.8: decay for a general finite-range cutoff, including its transpose. -/
theorem finiteRangeDefect : Interfaces.Defect.fcDefectStmt := by
  intro d _ A ι hA hι
  obtain ⟨c, α, C, hc, hc', hα, hα', hC, Cp, hp, nδ, H⟩ :=
    Deductions.Defect.fixedCutoff_defect_decay_and_tail (d := d) hA hι
  refine ⟨c, α, C, Cp, fun δ => (nδ δ : ℤ), ⟨hc, hc'⟩, ⟨hα, hα'⟩, hC, hp, ?_⟩
  intro γ cstar P hP κ ν r
  have hDecay {f : ShellSequence d → Vec d → Mat d} (p : ℝ) (hp : 1 ≤ p) :
      Interfaces.Defect.fcDefectDecayAt P f ν r A ι c α C p (Cp p) := by
    intro hf hκ _ n hn z
    have Hn := H hP hκ ν hf n hn z
    exact ⟨Hn.1, (Hn.2.1 p hp).1, (Hn.2.1 p hp).2⟩
  have hTail {f : ShellSequence d → Vec d → Mat d} (δ : ℝ) (hδ : 0 < δ) :
      Interfaces.Defect.fcDefectTailAt P f ν r A ι c α C δ (nδ δ : ℤ) := by
    intro hf hκ _ n hn hNn z
    have Hn := H hP hκ ν hf n hn z
    exact Hn.2.2.1 δ hδ hNn
  refine ⟨fun p hp => ⟨hDecay p hp, hDecay p hp⟩, fun δ hδ => ⟨hTail δ hδ, hTail δ hδ⟩, ?_⟩
  intro hclass
  refine ⟨SpontaneousStochasticity.Defect.finiteCutoff_class_neg.mpr hclass, ?_⟩
  intro hκ hs ht n hn z ω
  let s : {v : ℝ // 0 < v} := ⟨shellEffectiveConductivity (shellSkewCoeffLaw P ν hκ), hs⟩
  let st : {v : ℝ // 0 < v} :=
    ⟨shellEffectiveConductivity (shellSkewCoeffLaw P ν (stationarySkewField_neg hκ)), ht⟩
  have he : st = s := Subtype.ext (congrArg shellEffectiveConductivity (shellSkewCoeffLaw_neg_eq ν hκ))
  change Interfaces.Defect.fixedCutoffDefect (SpontaneousStochasticity.Defect.finiteRangeCoeffFamily hκ ν) s n z ω =
    Interfaces.Defect.fixedCutoffDefect (SpontaneousStochasticity.Defect.finiteRangeCoeffFamily (stationarySkewField_neg hκ) ν)
      st n z ω
  rw [he]
  exact ((H hP hκ ν hclass n hn z).2.2.2.1 ω).2.symm

end SpontaneousStochasticity.Deductions.Defect
