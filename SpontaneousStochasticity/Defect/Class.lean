module

public import SpontaneousStochasticity.Grad.MeanDefect
public import SpontaneousStochasticity.CoarseObservables.Multiscale
public import SpontaneousStochasticity.Grad.CutoffConductivity
public import Homogenization.Book.Ch04.CoeffFamily

/-! # The finite-range class for fixed-cutoff defect decay -/

public section

namespace SpontaneousStochasticity.Defect

open Homogenization Homogenization.Book MeasureTheory
open Blocks CoarseObservables Grad

variable {d : ℕ} {P : ProbabilityMeasure (ShellSequence d)}

/-- The Chapter 2 cube coefficients of a realization with positive viscosity. -/
@[expose] noncomputable def finiteRangeCoeffFamily
    {κ : ShellSequence d → Vec d → Mat d} {ρ : ℝ} (hκ : IsStationarySkewField P κ ρ)
    (ν : {v : ℝ // 0 < v}) (ω : ShellSequence d) : Ch02.TriadicCoeffFamily d :=
  Ch04.triadicCoeffFamilyOfAELocallyUniformlyEllipticField
    (skewRegCoeff ν (shellSkewContinuous hκ.2.1 ω))
    (skewRegCoeff_locallyUniformlyElliptic ν ν.2 (shellSkewContinuous hκ.2.1 ω) (hκ.2.2.1 ω))

/-- The admission conditions at the cutoff scale for a skew field with cutoff scale `r`.
The moment is the genuine Lᵖ norm on the shell probability space. -/
@[expose] noncomputable def IsFixedCutoffClass
    (P : ProbabilityMeasure (ShellSequence d)) (κ : ShellSequence d → Vec d → Mat d)
    (ν : {v : ℝ // 0 < v}) (r : ℤ) (A₀ ι c : ℝ) : Prop :=
  ∃ hκ : IsStationarySkewField P κ (Real.sqrt (d : ℝ) * (3 : ℝ) ^ r),
    let μ := shellSkewCoeffLaw P ν hκ
    (∃ hpos : 0 < shellEffectiveConductivity μ,
      let Z := fun ω => relativeCoarseEllipticity (originCube d r) (finiteRangeCoeffFamily hκ ν ω)
        (1 / 64) ⟨shellEffectiveConductivity μ, hpos⟩
      AEStronglyMeasurable Z P.toMeasure ∧
        ∀ p : ℝ, 1 ≤ p →
          eLpNorm Z (ENNReal.ofReal p) P.toMeasure ≤ ENNReal.ofReal (A₀ * p ^ ι)) ∧
      shellMeanDefect μ r ≤ c

/-- At the retained cutoff the reference in the class is exactly the
effective diffusivity. -/
theorem retainedCutoff_mem_fixedCutoffClass_iff {gamma cstar : ℝ}
    (hP : ShellLaw d gamma cstar P) (ν : {v : ℝ // 0 < v}) (r : ℤ) (A₀ ι c : ℝ) :
    let hκ := retainedShellSum_cutoff_isStationarySkewField hP r
    let Z := fun ω => relativeCoarseEllipticity (originCube d r) (finiteRangeCoeffFamily hκ ν ω)
      (1 / 64) (effectiveDiffusivity P hP r ν)
    IsFixedCutoffClass P (fun ω x => retainedShellSum r ∅ ∅ ω x) ν r A₀ ι c ↔
      (AEStronglyMeasurable Z P.toMeasure ∧
        ∀ p : ℝ, 1 ≤ p →
          eLpNorm Z (ENNReal.ofReal p) P.toMeasure ≤ ENNReal.ofReal (A₀ * p ^ ι)) ∧
      shellMeanDefect (shellSkewCoeffLaw P ν hκ) r ≤ c := by
  dsimp only
  let hκ := retainedShellSum_cutoff_isStationarySkewField hP r
  let μ := shellSkewCoeffLaw P ν hκ
  let s := effectiveDiffusivity P hP r ν
  have he : shellEffectiveConductivity μ = s := retainedCutoff_shellEffectiveConductivity_eq hP r ν
  have hp : 0 < shellEffectiveConductivity μ := he.symm ▸ s.2
  have href : (⟨shellEffectiveConductivity μ, hp⟩ : {v : ℝ // 0 < v}) = s :=
    Subtype.ext he
  constructor
  · rintro ⟨_, ⟨_, hm⟩, hJ⟩
    rw [href] at hm
    exact ⟨hm, hJ⟩
  · rintro ⟨hm, hJ⟩
    refine ⟨hκ, ⟨hp, ?_⟩, hJ⟩
    rw [href]
    exact hm

end SpontaneousStochasticity.Defect
