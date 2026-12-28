module

public import SpontaneousStochasticity.Statements.Defs.BoundedLipschitzDist
public import SpontaneousStochasticity.Statements.Defs.GaussianLaw
public import SpontaneousStochasticity.Statements.Defs.IsInviscidLimitFamily
public import SpontaneousStochasticity.Statements.Defs.RescaledTimeLaw
public import SpontaneousStochasticity.Statements.Defs.ShellLaw
public import SpontaneousStochasticity.Viscous.Assembly.Law

/-! # Gaussian approximation interfaces -/

public section

namespace SpontaneousStochasticity.Interfaces.Gauss

open Homogenization MeasureTheory
open scoped ENNReal NNReal

/-- The triadic index of the inviscid spreading length. -/
@[expose] def isGaussianTimeScale (R : ℝ) (m : ℤ) : Prop :=
  (3 : ℝ) ^ m ≤ R ∧ R < (3 : ℝ) ^ (m + 1)

/-- The Gaussian time scale is uniquely specified by its two inequalities. -/
@[expose] def gaussianTimeScaleExistsUniqueStmt : Prop :=
  ∀ (gamma cstar : ℝ) (hg : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32) (hcstar : 0 < cstar)
    (t : ℝ≥0), 0 < t →
      ∃! m, isGaussianTimeScale (inviscidSpreadingLength hg hcstar t) m

/-- Gaussian approximation and closed-ball mass. -/
@[expose] noncomputable def gaussianStmt : Prop :=
  ∀ (d : ℕ) (hd : 2 ≤ d), ∃ Cd : ℝ,
    ∀ (cstar : ℝ) (hcstar : 0 < cstar),
      ∃ (gamma0 : {g : ℝ // 0 < g ∧ g ≤ (1 : ℝ) / 32}) (c C : ℝ), 0 < c ∧ 0 < C ∧
        ∀ (gamma : ℝ) (hg0 : 0 < gamma ∧ gamma ≤ gamma0.1)
          (P : ProbabilityMeasure (ShellSequence d)), ShellLaw d gamma cstar P →
          let hg : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32 :=
            ⟨hg0.1, hg0.2.trans gamma0.2.2⟩
          let viscous := Viscous.livePathLawFor hd hg
          let normal := gaussianLaw (0 : Vec d) (Matrix.diagonal (fun _ => 2))
            (Matrix.PosSemidef.diagonal (fun _ => by norm_num))
          let probabilityBound :=
            ENNReal.ofReal
              (1 - Real.exp (-c * Real.rpow gamma (-(1 : ℝ) / 3) *
                Real.rpow |Real.log gamma| (-7)))
          let bounds := fun (law : ProbabilityMeasure (Vec d)) =>
            boundedLipschitzDist law normal ≤ C * Real.rpow gamma (1 / 96) ∧
              ∀ (r : ℝ), 0 < r → ∀ y : Vec d,
                (law.toMeasure {z | euclideanDist z y ≤ r}).toReal ≤
                  Cd * r ^ d + C * Real.rpow gamma ((d : ℝ) / (96 * (d + 1)))
          (∀ (t : ℝ≥0) (ht : 0 < t) (m : ℤ),
            isGaussianTimeScale (inviscidSpreadingLength hg hcstar t) m →
            ∀ (nu : {v : ℝ // 0 < v}), nu.1 ≤ Real.rpow 3 (gamma * (m : ℝ)) →
              ∃ E : Set (ShellSequence d), ∃ hE : E ⊆ OmegaReg d gamma,
                MeasurableSet E ∧ probabilityBound ≤ P.toMeasure E ∧
                ∀ j, ∀ hj : j ∈ E,
                  bounds (rescaledTimeLaw hg hcstar t ht (viscous ⟨j, hE hj⟩ nu 0))) ∧
          ∀ (A : Set (ShellSequence d)) (hAreg : A ⊆ OmegaReg d gamma)
            (L : A → Vec d → PathLaw d), IsInviscidLimitFamily P viscous A hAreg L →
            ∀ (t : ℝ≥0) (ht : 0 < t),
              ∃ E : Set (ShellSequence d), ∃ hE : E ⊆ A,
                MeasurableSet E ∧ probabilityBound ≤ P.toMeasure E ∧
                ∀ j, ∀ hj : j ∈ E, bounds (rescaledTimeLaw hg hcstar t ht (L ⟨j, hE hj⟩ 0))

/-- The two Gaussian bounds on their respective events. -/
@[expose] def gaussianBoundsStmt : Prop := gaussianStmt

end SpontaneousStochasticity.Interfaces.Gauss
