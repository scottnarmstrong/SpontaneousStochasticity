module

public import SpontaneousStochasticity.Defect.Class
public import SpontaneousStochasticity.Grad.MeanDefect
public import SpontaneousStochasticity.CoarseObservables.Multiscale
public import Homogenization.Book.Ch04.CoeffFamily

/-! # Finite-range cutoff defect interfaces -/

public section

namespace SpontaneousStochasticity.Interfaces.Defect

open Homogenization Homogenization.Book MeasureTheory
open Algsuperdiff.Frozen.Assumptions (ShellField)
open Blocks CoarseObservables Grad
open scoped ENNReal

/-- Characterize membership by the two own-scale estimates. -/
@[expose] def fcClassStmt : Prop :=
  ∀ (d : ℕ) (P : ProbabilityMeasure (ShellSequence d))
    (κ : ShellSequence d → Vec d → Mat d) (ν : {v : ℝ // 0 < v})
    (r : ℤ) (A₀ ι c : ℝ), 1 ≤ A₀ → 1 ≤ ι → 0 < c →
    ∀ (hκ : IsStationarySkewField P κ (Real.sqrt (d : ℝ) * (3 : ℝ) ^ r))
      (hs : 0 < shellEffectiveConductivity (shellSkewCoeffLaw P ν hκ)),
      let μ := shellSkewCoeffLaw P ν hκ
      let Z := fun ω => relativeCoarseEllipticity (originCube d r) (SpontaneousStochasticity.Defect.finiteRangeCoeffFamily hκ ν ω)
        (1 / 64) ⟨shellEffectiveConductivity μ, hs⟩
      SpontaneousStochasticity.Defect.IsFixedCutoffClass P κ ν r A₀ ι c ↔
        (AEStronglyMeasurable Z P.toMeasure ∧
          ∀ p : ℝ, 1 ≤ p →
            eLpNorm Z (ENNReal.ofReal p) P.toMeasure ≤ ENNReal.ofReal (A₀ * p ^ ι)) ∧
        shellMeanDefect μ r ≤ c

/-- The defect `ηₙ(z)`. -/
@[expose] noncomputable def fixedCutoffDefect {d : ℕ} [NeZero d]
    (a : ShellSequence d → Ch02.TriadicCoeffFamily d)
    (s : {v : ℝ // 0 < v}) (n : ℤ) (z : Vec d) (ω : ShellSequence d) : ℝ :=
  Ch02.HomogenizationErrorOnCube (originCube d n) (1 / 32) .infinity (.finite 2)
    (a (ShellField.translateSequence z ω)) (scalarMatrix s.1)

/-- The three moment and mean clauses at fixed constants. -/
@[expose] def fcDefectDecayAt {d : ℕ} [NeZero d] (P : ProbabilityMeasure (ShellSequence d))
    (κ : ShellSequence d → Vec d → Mat d) (ν : {v : ℝ // 0 < v})
    (r : ℤ) (A₀ ι c α C p Cp : ℝ) : Prop :=
  SpontaneousStochasticity.Defect.IsFixedCutoffClass P κ ν r A₀ ι c →
    ∀ (hκ : IsStationarySkewField P κ (Real.sqrt (d : ℝ) * (3 : ℝ) ^ r))
      (hs : 0 < shellEffectiveConductivity (shellSkewCoeffLaw P ν hκ))
      (n : ℤ), r ≤ n → ∀ z : Vec d,
      let μ := shellSkewCoeffLaw P ν hκ
      let s : {v : ℝ // 0 < v} := ⟨shellEffectiveConductivity μ, hs⟩
      let a := SpontaneousStochasticity.Defect.finiteRangeCoeffFamily hκ ν
      let rate := (3 : ℝ) ^ (-α * ((n - r : ℤ) : ℝ))
      shellMeanDefect μ n ≤ C * rate ∧
        eLpNorm (fun ω => relativeCoarseEllipticity (originCube d n)
          (a (ShellField.translateSequence z ω)) (1 / 32) s)
          (ENNReal.ofReal p) P.toMeasure ≤ ENNReal.ofReal Cp ∧
        eLpNorm (fixedCutoffDefect a s n z) (ENNReal.ofReal p) P.toMeasure ≤ ENNReal.ofReal (Cp * rate)

/-- The tail clause of the defect estimate at fixed constants. -/
@[expose] def fcDefectTailAt {d : ℕ} [NeZero d] (P : ProbabilityMeasure (ShellSequence d))
    (κ : ShellSequence d → Vec d → Mat d) (ν : {v : ℝ // 0 < v})
    (r : ℤ) (A₀ ι c α C δ : ℝ) (nδ : ℤ) : Prop :=
  SpontaneousStochasticity.Defect.IsFixedCutoffClass P κ ν r A₀ ι c →
    ∀ (hκ : IsStationarySkewField P κ (Real.sqrt (d : ℝ) * (3 : ℝ) ^ r))
      (hs : 0 < shellEffectiveConductivity (shellSkewCoeffLaw P ν hκ))
      (n : ℤ), r ≤ n → r + nδ ≤ n → ∀ z : Vec d,
      let s : {v : ℝ // 0 < v} := ⟨shellEffectiveConductivity (shellSkewCoeffLaw P ν hκ), hs⟩
      let η := fixedCutoffDefect (SpontaneousStochasticity.Defect.finiteRangeCoeffFamily hκ ν) s n z
      P.toMeasure.real {ω | δ * (3 : ℝ) ^ (-α * ((n - r : ℤ) : ℝ)) < η ω} ≤
        C * Real.exp (-c * (3 : ℝ) ^ (c * ((n - r : ℤ) : ℝ)))

/-- The transposition clause of the defect statement. -/
@[expose] def fcSameTransposeDefect {d : ℕ} [NeZero d] (P : ProbabilityMeasure (ShellSequence d))
    (κ : ShellSequence d → Vec d → Mat d) (ν : {v : ℝ // 0 < v})
    (r : ℤ) (A₀ ι c : ℝ) : Prop :=
  SpontaneousStochasticity.Defect.IsFixedCutoffClass P κ ν r A₀ ι c →
    SpontaneousStochasticity.Defect.IsFixedCutoffClass P (fun ω x => -κ ω x) ν r A₀ ι c ∧
    ∀ (hκ : IsStationarySkewField P κ (Real.sqrt (d : ℝ) * (3 : ℝ) ^ r))
      (hs : 0 < shellEffectiveConductivity (shellSkewCoeffLaw P ν hκ))
      (ht : 0 < shellEffectiveConductivity (shellSkewCoeffLaw P ν (stationarySkewField_neg hκ)))
      (n : ℤ), r ≤ n → ∀ z ω,
      fixedCutoffDefect (SpontaneousStochasticity.Defect.finiteRangeCoeffFamily hκ ν)
          ⟨shellEffectiveConductivity (shellSkewCoeffLaw P ν hκ), hs⟩ n z ω =
        fixedCutoffDefect (SpontaneousStochasticity.Defect.finiteRangeCoeffFamily (stationarySkewField_neg hκ) ν)
          ⟨shellEffectiveConductivity (shellSkewCoeffLaw P ν (stationarySkewField_neg hκ)), ht⟩ n z ω

/-- The mean defect and defect moments decay while the ellipticity moments stay bounded. -/
@[expose] def fcDefectDecayStmt : Prop :=
  ∀ (d : ℕ) [NeZero d] (A₀ ι : ℝ), 1 ≤ A₀ → 1 ≤ ι →
    ∃ c α C : ℝ, c ∈ Set.Ioc 0 (1 / 4) ∧ α ∈ Set.Ioc 0 (1 / 4) ∧ 0 < C ∧
      ∀ p : ℝ, 1 ≤ p → ∃ Cp : ℝ, 0 < Cp ∧
      ∀ (γ cstar : ℝ) (P : ProbabilityMeasure (ShellSequence d)), ShellLaw d γ cstar P →
        ∀ (κ : ShellSequence d → Vec d → Mat d) (ν : {v : ℝ // 0 < v}) (r : ℤ),
          fcDefectDecayAt P κ ν r A₀ ι c α C p Cp ∧
          fcDefectDecayAt P (fun ω x => -κ ω x) ν r A₀ ι c α C p Cp ∧
          fcSameTransposeDefect P κ ν r A₀ ι c

/-- The exceptional defect tail. -/
@[expose] def compositeErrorTailStmt : Prop :=
  ∀ (d : ℕ) [NeZero d] (A₀ ι : ℝ), 1 ≤ A₀ → 1 ≤ ι →
    ∃ c α C : ℝ, c ∈ Set.Ioc 0 (1 / 4) ∧ α ∈ Set.Ioc 0 (1 / 4) ∧ 0 < C ∧
      ∀ δ : ℝ, 0 < δ → ∃ nδ : ℤ,
        ∀ (γ cstar : ℝ) (P : ProbabilityMeasure (ShellSequence d)), ShellLaw d γ cstar P →
          ∀ (κ : ShellSequence d → Vec d → Mat d) (ν : {v : ℝ // 0 < v}) (r : ℤ),
            fcDefectTailAt P κ ν r A₀ ι c α C δ nδ ∧
            fcDefectTailAt P (fun ω x => -κ ω x) ν r A₀ ι c α C δ nδ ∧
            fcSameTransposeDefect P κ ν r A₀ ι c

/-- The two conclusions of the defect proposition at a common choice of parameters. -/
@[expose] def fcDefectAt (d : ℕ) [NeZero d] (A₀ ι c α C : ℝ)
    (Cp : ℝ → ℝ) (nδ : ℝ → ℤ) : Prop :=
  c ∈ Set.Ioc 0 (1 / 4) ∧ α ∈ Set.Ioc 0 (1 / 4) ∧ 0 < C ∧
  (∀ p : ℝ, 1 ≤ p → 0 < Cp p) ∧
  ∀ (γ cstar : ℝ) (P : ProbabilityMeasure (ShellSequence d)), ShellLaw d γ cstar P →
    ∀ (κ : ShellSequence d → Vec d → Mat d) (ν : {v : ℝ // 0 < v}) (r : ℤ),
      (∀ p : ℝ, 1 ≤ p →
        fcDefectDecayAt P κ ν r A₀ ι c α C p (Cp p) ∧
        fcDefectDecayAt P (fun ω x => -κ ω x) ν r A₀ ι c α C p (Cp p)) ∧
      (∀ δ : ℝ, 0 < δ →
        fcDefectTailAt P κ ν r A₀ ι c α C δ (nδ δ) ∧
        fcDefectTailAt P (fun ω x => -κ ω x) ν r A₀ ι c α C δ (nδ δ)) ∧
      fcSameTransposeDefect P κ ν r A₀ ι c

/-- The decay and exceptional tail use the same class and rate parameters. -/
@[expose] def fcDefectStmt : Prop :=
  ∀ (d : ℕ) [NeZero d] (A₀ ι : ℝ), 1 ≤ A₀ → 1 ≤ ι →
    ∃ (c α C : ℝ) (Cp : ℝ → ℝ) (nδ : ℝ → ℤ), fcDefectAt d A₀ ι c α C Cp nδ

/-- Choose the two depths and the cutoff smallness before admitting a field.
The coefficient `C₁'` is supplied as a function of the smoothing depth. -/
@[expose] def fcDefectParameterChoiceStmt : Prop :=
  ∀ (d : ℕ) [NeZero d] (A₀ ι : ℝ), 1 ≤ A₀ → 1 ≤ ι →
    ∀ Cd : ℝ, 0 < Cd →
    let M₁ := 2 * (Real.sqrt (2 * A₀ + 1) + Cd) ^ 2
    ∀ C₂ : ℝ, 0 < C₂ → ∀ C₁' : ℕ → ℝ, (∀ ks, 0 < C₁' ks) →
      ∃ ks : ℕ, 1 ≤ ks ∧ C₂ * (3 : ℝ) ^ (-(7 / 4 : ℝ) * (ks : ℝ)) ≤ 1 / 6 ∧
        ∃ kv : ℕ, 1 ≤ kv ∧ C₁' ks * ((3 : ℝ) ^ (-(d : ℝ) * (kv : ℝ)) * M₁) ≤ 1 / 6 ∧
        ∃ c : ℝ, c ∈ Set.Ioc 0 (1 / 4) ∧ C₁' ks * c ≤ 1 / 6 ∧
          ∀ C₃ : ℝ, 0 < C₃ →
            let q₀ := (C₃ + 1 / 2) / (C₃ + 1)
            ∃ α αFC : ℝ, α ∈ Set.Ioc 0 (1 / 4) ∧
              q₀ * (3 : ℝ) ^ (α * ((ks + kv : ℕ) : ℝ)) < 1 ∧
              αFC = min (1 / 192) (α / 8) / 2

end SpontaneousStochasticity.Interfaces.Defect
