module

public import SpontaneousStochasticity.Sharp.Flip.Detector
public import SpontaneousStochasticity.Sharp.Spectrum.DerivativeObservations
public import SpontaneousStochasticity.Statements.Defs.IsInviscidLimitFamily

/-! # Gaussian approximation, non-Gaussianity and the velocity of one shell -/

public section

namespace SpontaneousStochasticity.PathResults

open Algsuperdiff.Frozen.Assumptions Homogenization MarkovProcess MeasureTheory Set
open Gauss Sharp Sharp.Spectrum TranslationSpectral Viscous
open scoped ENNReal NNReal ComplexConjugate

noncomputable section

/-- The error before multiplication by the uniform constant in Proposition 2.10. -/
@[expose] def gaussianError (γ p : ℝ) : ℝ :=
  gaussianLogScale γ ^ 4 * Real.sqrt (γ * (p + gaussianLogScale γ))

/-- Both estimates of Proposition 2.10 on a single sample, simultaneously for all balls. -/
@[expose] def gaussianBounds {d : ℕ} (Cd C e : ℝ) (μ : ProbabilityMeasure (Vec d)) : Prop :=
  boundedLipschitzDist μ (normal d) ≤ C * e ∧
  ∀ r : ℝ, 0 < r → ∀ y : Vec d, μ.toMeasure {z | euclideanDist z y ≤ r} ≤
    ENNReal.ofReal (Cd * r ^ d + C * e ^ ((d : ℝ) / (d + 1)))

/-- Proposition 2.10. Every order has the same probability guarantee at positive
viscosity and in the limit. The two good events can be different. -/
@[expose] def gaussianApproximationStmt : Prop :=
  ∀ (d : ℕ) (hd : 2 ≤ d), ∃ Cd : ℝ, 0 < Cd ∧
  ∀ (cstar : ℝ) (hc : 0 < cstar), ∃ (g : Ioc (0 : ℝ) (1/32)) (C : ℝ), 0 < C ∧
  ∀ (γ : ℝ) (hγ : 0 < γ ∧ γ ≤ g.1) (P : ProbabilityMeasure (ShellSequence d)),
    ShellLaw d γ cstar P →
    let hg : 0 < γ ∧ γ ≤ 1/32 := ⟨hγ.1, hγ.2.trans g.2.2⟩
    let V := livePathLawFor hd hg
    ∀ (t : ℝ≥0) (ht : 0 < t) (m : ℤ),
      Interfaces.Gauss.isGaussianTimeScale (inviscidSpreadingLength hg hc t) m →
    ∀ p : ℝ, 1 ≤ p →
      let good := fun L : PathLaw d =>
        gaussianBounds Cd C (gaussianError γ p) (rescaledTimeLaw hg hc t ht L)
      (∀ ν : Ioi (0 : ℝ), ν.1 ≤ Real.rpow 3 (γ * m) →
        ∃ E : Set (ShellSequence d), ∃ hE : E ⊆ OmegaReg d γ,
          MeasurableSet E ∧ ENNReal.ofReal (1 - Real.exp (-p)) ≤ P.toMeasure E ∧
          ∀ j, ∀ hj : j ∈ E, good (V ⟨j, hE hj⟩ ν 0)) ∧
      ∀ (A : Set (ShellSequence d)) (hA : A ⊆ OmegaReg d γ) (L : A → Vec d → PathLaw d),
        IsInviscidLimitFamily P V A hA L →
        ∃ E : Set (ShellSequence d), ∃ hE : E ⊆ A,
          MeasurableSet E ∧ ENNReal.ofReal (1 - Real.exp (-p)) ≤ P.toMeasure E ∧
          ∀ j, ∀ hj : j ∈ E, good (L ⟨j, hE hj⟩ 0)

/-- Proposition 2.12. The two-frequency statistic and the distance from all
Gaussian laws have lower bounds of order square root of the exponent. -/
@[expose] def deviationStmt : Prop :=
  ∀ (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ) (hc : 0 < cstar),
  ∃ (g : Ioc (0 : ℝ) (1/32)) (c : ℝ), 0 < c ∧
  ∀ (γ : ℝ) (hγ : 0 < γ ∧ γ ≤ g.1) (P : ProbabilityMeasure (ShellSequence d)),
    ShellLaw d γ cstar P →
    let hg : 0 < γ ∧ γ ≤ 1/32 := ⟨hγ.1, hγ.2.trans g.2.2⟩
    ∀ (A : Set (ShellSequence d)) (hA : A ⊆ OmegaReg d γ) (L : A → Vec d → PathLaw d),
      IsInviscidLimitFamily P (livePathLawFor hd hg) A hA L →
    ∀ (t : ℝ≥0) (ht : 0 < t),
      let i : Fin d := ⟨0, by omega⟩
      let μ := P.toMeasure.comap ((↑) : A → ShellSequence d)
      let law := fun j : A => rescaledTimeLaw hg hc t ht (L j 0)
      let φ := fun (j : A) (n : ℝ) => Flip.frequency i n (law j)
      let Y := fun j => |(φ j 2 * (conj (φ j 1)) ^ 2).im|
      let D := fun j => gaussianFitDistance (law j)
      Integrable Y μ ∧ Integrable D μ ∧
        c * Real.sqrt γ ≤ ∫ j, Y j ∂μ ∧ c / 10 * Real.sqrt γ ≤ ∫ j, D j ∂μ

/-- Lemma 9.7. The fourth moment is bounded in dimension alone and the
Gaussian-weighted directional spectral moment is bounded below. -/
@[expose] def shellVelocityStmt : Prop :=
  ∀ (d : ℕ) (hd : 2 ≤ d), ∃ C : ℝ, 0 < C ∧
  ∀ (cstar : ℝ), 0 < cstar → ∃ c : ℝ, 0 < c ∧
  ∀ (γ : ℝ) (P : ProbabilityMeasure (ShellSequence d)) (hP : ShellLaw d γ cstar P) (i : Fin d),
    let f := fun j : ShellSequence d => drift j 0 i
    let μ : Measure (EuclideanSpace ℝ (Fin d)) := shellSpectralMeasure hP (driftL2 hP (by omega) i)
    let w := fun ξ : EuclideanSpace ℝ (Fin d) => (ξ i)^2 * Real.exp (-18 * ‖ξ‖^2)
    Integrable (fun j => |f j| ^ 4) P.toMeasure ∧
      (∫ j, |f j| ^ 4 ∂P.toMeasure) ≤ C ∧ Integrable w μ ∧ c ≤ ∫ ξ, w ξ ∂μ

end

end SpontaneousStochasticity.PathResults
