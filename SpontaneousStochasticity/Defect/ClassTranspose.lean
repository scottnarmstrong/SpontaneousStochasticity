module

public import SpontaneousStochasticity.Defect.Transpose
import SpontaneousStochasticity.Grad.AnnealedAdjoint

/-! # The finite-range admission condition under transposition -/

public section

namespace SpontaneousStochasticity.Defect

open Homogenization (Mat Vec originCube)
open Grad
open CoarseObservables (relativeCoarseEllipticity)

/-- Transposition preserves the cutoff class with its original three
constants and cutoff scale. -/
theorem finiteCutoff_class_neg {d : ℕ} [NeZero d] {P : MeasureTheory.ProbabilityMeasure (ShellSequence d)}
    {κ : ShellSequence d → Vec d → Mat d} {ν : {v : ℝ // 0 < v}} {r : ℤ} {A₀ ι c : ℝ} :
    IsFixedCutoffClass P (fun ω x => -κ ω x) ν r A₀ ι c ↔ IsFixedCutoffClass P κ ν r A₀ ι c := by
  have hneg {f : ShellSequence d → Vec d → Mat d} (h : IsFixedCutoffClass P f ν r A₀ ι c) :
      IsFixedCutoffClass P (fun ω x => -f ω x) ν r A₀ ι c := by
    obtain ⟨hκ, ⟨hs, hZ⟩, hJ⟩ := h
    let hκ' := stationarySkewField_neg hκ
    have hμ := shellSkewCoeffLaw_neg_eq ν hκ
    have hs' : 0 < shellEffectiveConductivity (shellSkewCoeffLaw P ν hκ') := hμ.symm ▸ hs
    let s : {v : ℝ // 0 < v} := ⟨shellEffectiveConductivity (shellSkewCoeffLaw P ν hκ), hs⟩
    let s' : {v : ℝ // 0 < v} := ⟨shellEffectiveConductivity (shellSkewCoeffLaw P ν hκ'), hs'⟩
    have he : s' = s := Subtype.ext (congrArg shellEffectiveConductivity hμ)
    have hG : (fun ω => relativeCoarseEllipticity (originCube d r) (finiteRangeCoeffFamily hκ' ν ω)
        (1 / 64) s') = fun ω => relativeCoarseEllipticity (originCube d r) (finiteRangeCoeffFamily hκ ν ω)
        (1 / 64) s := by
      rw [he]
      exact funext fun ω => (finiteCutoff_sample_gauges_neg hκ ν (originCube d r) (1 / 64) s ω).1
    refine ⟨hκ', ⟨hs', ?_⟩, hμ.symm ▸ hJ⟩
    rw [← hG] at hZ
    exact hZ
  exact ⟨fun h => by simpa only [neg_neg] using hneg h, hneg⟩

end SpontaneousStochasticity.Defect
