module

public import SpontaneousStochasticity.PathResults.Interfaces.Heat
public import SpontaneousStochasticity.PathResults.Interfaces.Scales
public import SpontaneousStochasticity.Localexit.ComparisonEvent

/-! # Translated Green estimates, diffusive scales and a prescribed-time step -/

public section

namespace SpontaneousStochasticity.PathResults

open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section4.Support
open Homogenization Homogenization.Book.Ch02 MarkovProcess MeasureTheory Set Gauss Viscous
open scoped ENNReal NNReal

noncomputable section

variable {d : ℕ} {γ cstar : ℝ} {P : ProbabilityMeasure (ShellSequence d)}

/-- The load estimate in Lemma 9.2. Quantifying every Hölder constant K
includes the exact seminorm and permits constant loads with K zero. -/
@[expose] def loadComparison (Q : Set (Vec d)) (ν σ factor : ℝ) (k : CoeffField d) : Prop :=
  ∀ (g : Vec d → Vec d) (K : ℝ), 0 ≤ K →
    (∀ x ∈ Q, ∀ y ∈ Q, vecNorm (g x - g y) ≤ K * Real.sqrt (vecNorm (x - y))) →
    ∀ u v : H10Function Q,
      IsDivFormWeakSolutionOn (fun x => ν • (1 : Mat d) + k x) Q u.toH1Function g →
      IsDivFormWeakSolutionOn (fun _ => σ • (1 : Mat d)) Q v.toH1Function g →
      eLpNorm (fun x => u.toH1Function.toFun x - v.toH1Function.toFun x)
        ∞ (volume.restrict Q) ≤ ENNReal.ofReal (factor * K)

/-- The nonnegative amplitude of Proposition 2.1, with its full moment range. -/
@[expose] def amplitude (P : ProbabilityMeasure (ShellSequence d)) (γ B : ℝ)
    (E : ShellSequence d → ℝ) : Prop :=
  (∀ j, 0 ≤ E j) ∧ Measurable E ∧
  ∀ q : ℝ, 1 ≤ q → q ≤ B⁻¹ * γ⁻¹ * |Real.log γ|⁻¹ →
    (∫⁻ j, ENNReal.ofReal (E j) ^ q ∂P.toMeasure) ^ q⁻¹ ≤
      ENNReal.ofReal (B * (Real.sqrt q + Real.sqrt |Real.log γ|) *
        Real.sqrt γ * |Real.log γ| ^ 3)

/-- The signed translate of a shell sample. -/
@[expose] def signedShift (z : Vec d) (neg : Bool) (j : ShellSequence d) : ShellSequence d :=
  let v := ShellField.translateSequence z j
  if neg then ShellField.negateSequence v else v

/-- All conclusions on the same amplitude and the same full event at each translate. -/
@[expose] def greenEstimates (hg : 0 < γ ∧ γ ≤ 1/32) (hP : ShellLaw d γ cstar P)
    (ν : Ioi (0 : ℝ)) (m : ℤ) (C : ℝ) (E : ShellSequence d → ℝ) : Prop :=
  let σ := (effectiveDiffusivity P hP m ν : ℝ)
  ∀ (z : Vec d) (neg : Bool),
    MeasurePreserving (signedShift z neg) P.toMeasure P.toMeasure ∧
    ∀ᵐ j ∂P.toMeasure, ∃ hj : j ∈ OmegaReg d γ,
      let Q := openCube z ((3 : ℝ)^m)
      let k := anchoredStream hg ⟨j, hj⟩
      let b := if neg then -k else k
      let e := E (signedShift z neg j)
      loadComparison Q ν σ (e * σ⁻¹ * (3 : ℝ) ^ (3 * (m : ℝ) / 2)) b ∧
      ∀ a : ℝ, 0 < a → ∃ G, greenDifference Q ν a b G ∧
        greenNorm Q G ≤ ENNReal.ofReal ((C*e + |a - σ| / a) * (3 : ℝ)^(2*m) / σ)

/-- Lemma 9.2. The translated load and full Green estimates for either sign,
with a dimension-only constant and one amplitude for all translates. -/
@[expose] def greenCubeStmt : Prop :=
  ∀ (d : ℕ), 2 ≤ d → ∃ C : ℝ, 0 < C ∧
  ∀ cstar : ℝ, 0 < cstar → ∃ (g : Ioc (0 : ℝ) (1/32)) (B : ℝ), 0 < B ∧
  ∀ (γ : ℝ) (hγ : 0 < γ ∧ γ ≤ g.1) (P : ProbabilityMeasure (ShellSequence d))
    (hP : ShellLaw d γ cstar P) (m : ℤ) (ν : Ioi (0 : ℝ)),
    ∃ E, amplitude P γ B E ∧ greenEstimates ⟨hγ.1, hγ.2.trans g.2.2⟩ hP ν m C E

/-- The scale condition in Lemma 9.3, with lower endpoint included. -/
@[expose] def diffusiveSide (γ A a s : ℝ) (n : ℤ) : Prop :=
  let l := A * Real.sqrt (gaussianLogScale γ) * Real.sqrt (a*s)
  l ≤ (3 : ℝ)^(n-2) ∧ (3 : ℝ)^(n-2) < 3*l

/-- Lemma 9.3. The four conclusions hold at the prescribed integer scale.
The onset is that in the proof of Lemma 7.11 and uses the same exit depth.
The amplitude is fixed before the time, the center and the sign. -/
@[expose] def diffusiveCubesStmt : Prop :=
  ∀ (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ) (hc : 0 < cstar),
    ∃ (g : Ioc (0 : ℝ) (1/32)) (p : ExitParameters) (A C b B : ℝ),
      1 ≤ A ∧ 0 < C ∧ 0 < b ∧ 0 < B ∧
    ∀ (γ : ℝ) (hγ : 0 < γ ∧ γ ≤ g.1) (P : ProbabilityMeasure (ShellSequence d))
      (hP : ShellLaw d γ cstar P),
      let hg : 0 < γ ∧ γ ≤ 1/32 := ⟨hγ.1, hγ.2.trans g.2.2⟩
      let ℓ := gaussianLogScale γ
      let u₀ := 48 * p.delta.1 ^ (-2 : ℤ)
      exitEstimates hd hg hP p b B ∧
      (∀ ν m z, ∀ u : ℝ, u₀ ≤ u →
        P.toMeasure {j | ENNReal.ofReal u < threshold hP p ν m z j} ≤
          ENNReal.ofReal (Real.exp (-(b * γ⁻¹ * ℓ ^ (-6 : ℤ) * u)))) ∧
      ∀ (ν : Ioi (0 : ℝ)), ν.1 ≤ 1 → ∀ n : ℤ,
        ∃ E, amplitude P γ B E ∧ greenEstimates hg hP ν n B E ∧
        ∀ t : ℝ≥0, 0 < t →
          let R := inviscidSpreadingLength hg hc t
          Interfaces.Gauss.isGaussianTimeScale R 0 →
          let a := R^2 / (t : ℝ)
          ∀ s : ℝ≥0, γ * (t : ℝ) / 2 ≤ s → s ≤ t → diffusiveSide γ A a s n →
          |(effectiveDiffusivity P hP n ν : ℝ) - a| ≤ C * Real.sqrt γ * ℓ * a ∧
          (∀ (z : Vec d) (j : OmegaReg d γ),
            threshold hP p ν (n-1) z j.1 ≤ ENNReal.ofReal u₀ →
            ∀ neg : Bool, ∀ x ∈ openCube z ((3 : ℝ)^(n-2)),
              let v := if neg then Gauge.negateOmegaReg j else j
              (livePathLawFor hd hg v ν x).toMeasure
                {w | ContinuousPath.exitTime (openCube z ((3 : ℝ)^(n-1))) w ≤ (s : ℝ≥0∞)} ≤
                ENNReal.ofReal (γ^4)) ∧
          (∀ σ : ℝ≥0, 0 < σ → (σ : ℝ) ≤ 2*a*s →
            Sharp.Spectrum.heatLaw d σ (openCube 0 ((3 : ℝ)^(n-2)))ᶜ ≤ ENNReal.ofReal (γ^4)) ∧
          ∀ (z : Vec d) (neg : Bool), ∀ᵐ j ∂P.toMeasure, ∃ hj : j ∈ OmegaReg d γ,
            let Q := openCube z ((3 : ℝ)^n)
            let k := anchoredStream hg ⟨j, hj⟩
            ∃ G, greenDifference Q ν a (if neg then -k else k) G ∧
              greenNorm Q G ≤ ENNReal.ofReal
                (C * (E (signedShift z neg j) + Real.sqrt γ * ℓ) * ℓ * s)

/-- Lemma 9.5. At every prescribed time in the interval the particle is
in the target ball and still alive with dimension-only positive probability. -/
@[expose] def prescribedStepStmt : Prop :=
  ∀ (d : ℕ) (hd : 2 ≤ d), ∃ p₀ : ℝ, p₀ ∈ Ioo (0 : ℝ) 1 ∧
  ∀ cstar : ℝ, 0 < cstar →
    ∃ (g : Ioc (0 : ℝ) (1/32)) (reg inj ε c C : ℝ),
      0 < reg ∧ 0 < inj ∧ ε ∈ Ioc (0 : ℝ) (1/4) ∧ 0 < c ∧ 0 < C ∧
    ∀ (γ : ℝ) (hγ : 0 < γ ∧ γ ≤ g.1) (P : ProbabilityMeasure (ShellSequence d))
      (hP : ShellLaw d γ cstar P),
      let hg : 0 < γ ∧ γ ≤ 1/32 := ⟨hγ.1, hγ.2.trans g.2.2⟩
      let D := Real.sqrt (cstar/γ)
      ∀ ν : Ioi (0 : ℝ), ν.1 ≤ D → ∀ y : Vec d,
        P.toMeasure (Localexit.localexitLowShellEvent
          (CoarseObservables.cutoffABKModel P hP ν) reg y ε)ᶜ ≤
            ENNReal.ofReal (Real.exp (-(c * ε^2 * γ⁻¹ * gaussianLogScale γ ^ (-6 : ℤ)))) ∧
        C * Real.sqrt γ * gaussianLogScale γ ^ (7/2 : ℝ) ≤ ε ∧
        ∀ e : Vec d, euclideanNorm e = 1 → ∀ j : OmegaReg d γ,
          j.1 ∈ Localexit.localexitComparisonEvent hP ν reg inj y ε →
          ∀ x : Vec d, euclideanDist x y ≤ 1/32 → ∀ s ∈ Icc (1 : ℝ) 2,
            let h := (s / D).toNNReal
            ENNReal.ofReal p₀ ≤ (livePathLawFor hd hg j ν x).toMeasure
              {w | euclideanDist (w h) (y + (1/8 : ℝ) • e) ≤ 1/32 ∧
                (h : ℝ≥0∞) < ContinuousPath.exitTime (openCube y 1) w}

end

end SpontaneousStochasticity.PathResults
