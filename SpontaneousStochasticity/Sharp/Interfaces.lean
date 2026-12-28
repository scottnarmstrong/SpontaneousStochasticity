module

public import SpontaneousStochasticity.Interfaces.Gauss
public import SpontaneousStochasticity.Statements.Defs.GaussianFitDistance
public import SpontaneousStochasticity.Gauss.Asymptotics
public import SpontaneousStochasticity.Gauge.Cutoff
public import SpontaneousStochasticity.Viscous.Exist.Occupation
public import Homogenization.Sobolev.Foundations.EuclideanL2CZ
public import Mathlib.Probability.Distributions.Gaussian.Real

/-! # The six estimates behind the theorem on spreading at a fixed time

All spatial tests are real. Space is in physical coordinates. In a step of duration
`h`, the auxiliary time runs from zero to one and the comparison generator is
`a Δ` with `a = σ h`. The two consumers use different choices of `σ`.
-/

public section

namespace SpontaneousStochasticity.Sharp

open Algsuperdiff.Frozen.Assumptions Homogenization MarkovProcess MeasureTheory ProbabilityTheory
open Set Viscous Gauss
open scoped ENNReal NNReal BoundedContinuousFunction Matrix.Norms.Elementwise

noncomputable section

variable {d : ℕ}

/-- The whole-space heat average at time `s ≥ 0`, including the point mass at zero. -/
@[expose] def heat (s : ℝ) (f : Vec d → ℝ) (x : Vec d) : ℝ :=
  ∫ y, f (x + y) ∂Measure.pi (fun _ : Fin d => gaussianReal 0 (2 * s.toNNReal))

/-- The spatial tests used for the zero-boundary Green identity. -/
@[expose] def interiorTest (Q : Set (Vec d)) (f : Vec d → ℝ) : Prop :=
  ContDiff ℝ (⊤ : ℕ∞) f ∧ HasCompactSupport f ∧ tsupport f ⊆ Q

/-- Norm control on the test and its Laplacian in units of a cube of side `l`. -/
@[expose] def testBound (l M : ℝ) (f : Vec d → ℝ) : Prop :=
  ∀ x, |f x| ≤ M ∧ l ^ 2 * |euclideanCoordLaplacian f x| ≤ M

/-- A compactly supported approximate heat evolution on the closed unit interval.
`V` is the time derivative. The derivatives are required only on the data. -/
@[expose] def heatPath (Q : Set (Vec d)) (l a M b : ℝ) (F V : ℝ → Vec d → ℝ) : Prop :=
  let I := Icc (0 : ℝ) 1
  let joint := fun U : ℝ → Vec d → ℝ =>
    ContinuousOn (Function.uncurry U) (I ×ˢ closure Q)
  joint F ∧ joint V ∧ joint (fun s => euclideanCoordLaplacian (F s)) ∧
  joint (fun s => euclideanCoordLaplacian (V s)) ∧
  ∀ s ∈ I, interiorTest Q (F s) ∧ interiorTest Q (V s) ∧
    testBound l M (F s) ∧ testBound l M (V s) ∧
    ∀ x : Vec d,
      HasDerivWithinAt (fun u => F u x) (V s x) I s ∧
      HasDerivWithinAt (fun u => euclideanCoordLaplacian (F u) x)
        (euclideanCoordLaplacian (V s) x) I s ∧
      |V s x - a * euclideanCoordLaplacian (F s) x| ≤ b

/-- Bounds for the nonconstant part of a smooth datum in units of `r`. -/
@[expose] def scaledDerivatives (r M : ℝ) (f : Vec d → ℝ) : Prop :=
  ContDiff ℝ (⊤ : ℕ∞) f ∧
  ∀ n : ℕ, 1 ≤ n → n ≤ 4 → ∀ x, r ^ n * ‖iteratedFDeriv ℝ n f x‖ ≤ M

/-- Heat part. Smoothing of a Lipschitz observable and localization by two
nested cutoffs. The amplitude and the derivative budget are separate so that
the constant test costs order one even on a large cube. -/
@[expose] def localizedHeatStmt : Prop :=
  ∀ d : ℕ, 2 ≤ d → ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
    (∀ (r K : ℝ), 0 < r → 0 ≤ K → ∀ g : Vec d →ᵇ ℝ,
      (∀ x y, |g x - g y| ≤ K * euclideanDist x y) →
      scaledDerivatives r (C * K * r) (heat (r ^ 2) g)) ∧
    ∀ (z : Vec d) (r l B M : ℝ), 0 < r → r ≤ l → 0 ≤ B → 0 ≤ M →
      ∀ f : Vec d → ℝ, (∀ x, |f x| ≤ B) → scaledDerivatives r M f →
      let L := l / r
      let b := C * (B + M) * Real.exp (-c * L ^ 2)
      ∃ F V : ℝ → Vec d → ℝ,
        heatPath (openCube z l) l (r ^ 2) (C * (B + L ^ 2 * M)) b F V ∧
        EqOn (F 0) f (openCube z (l / 3)) ∧
        (∀ x, |F 0 x| ≤ |f x|) ∧
        ∀ s ∈ Icc (0 : ℝ) 1, ∀ x,
          |F s x| ≤ B ∧ r * ‖fderiv ℝ (F s) x‖ ≤ C * (B + M) ∧
          (x ∈ openCube z (l / 6) →
            |F s x - heat (s * r ^ 2) f x| +
              r * ‖fderiv ℝ (F s) x - fderiv ℝ (heat (s * r ^ 2) f) x‖ ≤ b) ∧
          (x ∉ openCube z (l / 6) → ∀ ε : ℝ, 0 ≤ ε →
            (∀ y ∉ openCube z (l / 12), |f y| ≤ ε) → |F s x| ≤ ε + b)

/-- Killed expectation with strict survival. -/
@[expose] def killed (Q : Set (Vec d)) (L : Vec d → PathLaw d) (h : ℝ)
    (f : Vec d → ℝ) (x : Vec d) : ℝ :=
  ∫ w in {w | ENNReal.ofReal h < ContinuousPath.exitTime Q w},
    f (w h.toNNReal) ∂(L x).toMeasure

/-- The defect `R₀(-σ Δ f) - f`. On interior tests this is exactly `E A f`
in the normalized clock. -/
@[expose] def defect (Q : Set (Vec d)) (L : Vec d → PathLaw d) (σ : ℝ)
    (f : Vec d → ℝ) (x : Vec d) : ℝ :=
  (∫ w, occupationIntegral Q 0 (fun y => -σ * euclideanCoordLaplacian f y) w
    ∂(L x).toMeasure) - f x

/-- Relative elliptic error, only on the graph of the comparison Laplacian. -/
@[expose] def greenBound (Q : Set (Vec d)) (l : ℝ) (L : Vec d → PathLaw d)
    (σ η : ℝ) : Prop :=
  ∀ (f : Vec d → ℝ) (M : ℝ), 0 ≤ M → interiorTest Q f → testBound l M f →
    ∀ x ∈ Q, |defect Q L σ f x| ≤ η * M

/-- Green part. The deterministic-time identity, sup bound and bilinear
expansion with a product of the two elliptic errors. The last two terms of
the paired error account for localization of the two heat evolutions. -/
@[expose] def greenComparisonStmt : Prop :=
  ∀ (d : ℕ) (hd : 2 ≤ d) (γ : ℝ) (hg : 0 < γ ∧ γ ≤ 1 / 32)
    (j : OmegaReg d γ) (ν : Ioi (0 : ℝ)) (z : Vec d) (l h σ : ℝ),
    0 < l → 0 < h → 0 < σ →
    let Q := openCube z l
    let L := livePathLawFor hd hg j ν
    let R := livePathLawFor hd hg (Gauge.negateOmegaReg j) ν
    let D := defect Q L σ
    let a := σ * h
    ∀ (F V : ℝ → Vec d → ℝ) (M b : ℝ), 0 ≤ M → 0 ≤ b →
    heatPath Q l a M b F V →
    (∀ x ∈ Q,
      let u := fun s : ℝ => killed Q L (s * h)
        (fun y => D (V (1 - s)) y + (V (1 - s) y -
          a * euclideanCoordLaplacian (F (1 - s)) y)) x
      IntegrableOn u (Ioc 0 1) ∧
      killed Q L h (F 0) x - F 1 x =
        D (F 1) x - killed Q L h (D (F 0)) x - ∫ s in Ioc (0 : ℝ) 1, u s) ∧
    ∀ η : ℝ, 0 ≤ η → greenBound Q l L σ η →
    (∀ x ∈ Q, |killed Q L h (F 0) x - F 1 x| ≤ 3 * η * M + b) ∧
    ∀ (G W : ℝ → Vec d → ℝ) (N b' η' : ℝ), 0 ≤ N → 0 ≤ b' → 0 ≤ η' →
    heatPath Q l a N b' G W → greenBound Q l R σ η' →
    let main := fun s : ℝ =>
      ∫ x in Q, (-a * euclideanCoordLaplacian (G s) x) * D (F (1 - s)) x
    IntegrableOn main (Ioc 0 1) ∧
    |(∫ x in Q, G 0 x * (killed Q L h (F 0) x - F 1 x)) -
      ∫ s in Ioc (0 : ℝ) 1, main s| ≤
      l ^ d * (2 * η * M * (3 * η' * N + b') + η * M * b' + N * b)

/-- Change just the sign of the level-zero shell. -/
@[expose] def flipZero (j : ShellSequence d) : ShellSequence d :=
  fun n => if n = 0 then ShellField.negate (j 0) else j n

/-- Column divergence of the smooth shell, in the convention of the forward law. -/
@[expose] def drift (j : ShellSequence d) (x : Vec d) : Vec d :=
  fun i => ∑ k : Fin d, (j 0).deriv x (basisVec k) k i

/-- Elliptic part, first statement. A fixed translated cube, a fixed viscosity and
one event for all tests. The reference coefficient may vary on this event. -/
@[expose] def cubeErrorStmt : Prop :=
  ∀ (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ), 0 < cstar →
    ∃ (g₀ : Ioc (0 : ℝ) (1 / 32)) (C : ℝ), 0 < C ∧
    ∀ (γ : ℝ) (hγ : 0 < γ ∧ γ ≤ g₀.1) (P : ProbabilityMeasure (ShellSequence d)),
      ShellLaw d γ cstar P →
      let hg : 0 < γ ∧ γ ≤ 1 / 32 := ⟨hγ.1, hγ.2.trans g₀.2.2⟩
      ∀ (m : ℤ) (z : Vec d) (ν : Ioi (0 : ℝ)) (q : ℝ), 1 ≤ q →
        q ≤ C⁻¹ * γ⁻¹ * (gaussianLogScale γ)⁻¹ →
        let l := (3 : ℝ) ^ m
        let profile := Real.sqrt (ν.1 ^ 2 + cstar * γ⁻¹ * Real.rpow 3 (2 * γ * m))
        ∃ E : Set (ShellSequence d), ∃ hE : E ⊆ OmegaReg d γ,
          MeasurableSet E ∧ P.toMeasure Eᶜ ≤ ENNReal.ofReal (Real.exp (-q)) ∧
          ∀ j, ∀ hj : j ∈ E, ∀ σ : ℝ, 0 < σ → |σ / profile - 1| ≤ 1 / 2 →
            greenBound (openCube z l) l (livePathLawFor hd hg ⟨j, hE hj⟩ ν) σ
              (C * (|σ / profile - 1| + (gaussianLogScale γ) ^ 3 *
                Real.sqrt (γ * (q + gaussianLogScale γ))))

/-- Size of one of the localized waves in the normalized flip calculation. -/
@[expose] def waveBound (Q : Set (Vec d)) (f : Vec d → ℝ) (M : ℝ) : Prop :=
  interiorTest Q f ∧ ∀ x, |f x| ≤ M ∧ ‖fderiv ℝ f x‖ ≤ M ∧
    |euclideanCoordLaplacian f x| ≤ M

/-- Elliptic part, second step. The paired first variation of the Green defect
on the logarithmic cube, uniform over both smooth test functions. -/
@[expose] def driftInsertionStmt : Prop :=
  ∀ (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ), 0 < cstar →
    ∃ (g₀ : Ioc (0 : ℝ) (1 / 32)) (C : ℝ), 0 < C ∧
    ∀ (γ : ℝ) (hγ : 0 < γ ∧ γ ≤ g₀.1) (P : ProbabilityMeasure (ShellSequence d)),
      ShellLaw d γ cstar P →
      let hg : 0 < γ ∧ γ ≤ 1 / 32 := ⟨hγ.1, hγ.2.trans g₀.2.2⟩
      let D := Real.sqrt (cstar / γ)
      let ℓ := gaussianLogScale γ
      MeasurePreserving flipZero P.toMeasure P.toMeasure ∧
      ∀ (m : ℤ) (ν : Ioi (0 : ℝ)), ν.1 ≤ 1 →
        let l := (3 : ℝ) ^ m
        ℓ ≤ l → l < 3 * ℓ →
        let Q := openCube (0 : Vec d) l
        ∃ E : Set (ShellSequence d), MeasurableSet E ∧
          P.toMeasure Eᶜ ≤ ENNReal.ofReal (C * γ ^ 4) ∧
          ∀ j ∈ E, ∃ (hj : j ∈ OmegaReg d γ) (hj' : flipZero j ∈ OmegaReg d γ),
            let L := livePathLawFor hd hg ⟨j, hj⟩ ν
            let L' := livePathLawFor hd hg ⟨flipZero j, hj'⟩ ν
            ∀ (v w : Vec d → ℝ) (M N : ℝ), 0 ≤ M → 0 ≤ N →
              waveBound Q v M → waveBound Q w N →
              |(∫ x in Q, -euclideanCoordLaplacian w x *
                (defect Q L D v x - defect Q L' D v x)) -
                (2 / D) * ∫ x in Q, w x * vecDot (drift j x) (euclideanGradient v x)| ≤
                C * M * N * γ * ℓ ^ (d + 7)

/-- The two elliptic estimates shared by the parabolic parts. -/
@[expose] def ellipticStmt : Prop := cubeErrorStmt ∧ driftInsertionStmt

/-- The real drift observation. The outer spatial average has density `p₁`,
the inner increment has density `pₛ`. -/
@[expose] def shellSignal (i : Fin d) (T k : ℝ) (j : ShellSequence d) : ℝ :=
  ∫ s in Ioc (0 : ℝ) T, heat 1 (fun x =>
    heat s (fun y => drift j (x + y) i *
      (Real.exp (4 * s * k ^ 2) * Real.cos (2 * k * y i) -
       Real.exp (s * k ^ 2) * Real.cos (k * y i))) 0) 0

/-- Frequency and time range after moving the spreading scale to level zero. -/
@[expose] def signalScale (T k : ℝ) : Prop :=
  T ∈ Icc (1 : ℝ) 9 ∧ k ∈ Icc (1 / 3 : ℝ) 1 ∧ T * k ^ 2 ≤ 1

/-- Spectral part. Clipping makes the observation bounded even on the
exceptional event of the elliptic comparison. -/
@[expose] def shellSignalStmt : Prop :=
  ∀ (d : ℕ), 2 ≤ d → ∀ cstar : ℝ, 0 < cstar →
    ∃ c : ℝ, 0 < c ∧ ∀ (γ : ℝ) (P : ProbabilityMeasure (ShellSequence d)),
      ShellLaw d γ cstar P → ∀ (i : Fin d) (T k : ℝ), signalScale T k →
        Measurable (shellSignal i T k) ∧
        c ≤ ∫ j, min 1 |shellSignal i T k j| ∂P.toMeasure

/-- Absolute imaginary part of the two-frequency cubic. Real coordinates
avoid complexification of the weak Dirichlet equation. -/
@[expose] def detector (i : Fin d) (μ : ProbabilityMeasure (Vec d)) : ℝ :=
  let u := fun n : ℝ => ∫ x, Real.cos (n * x i) ∂μ.toMeasure
  let v := fun n : ℝ => ∫ x, Real.sin (n * x i) ∂μ.toMeasure
  |v 2 * (u 1 ^ 2 - v 1 ^ 2) - 2 * u 2 * u 1 * v 1|

/-- Flip part. At positive viscosity the loss in detecting the clipped signal is
at most the quadratic comparison error. The averaging set may be any measurable
regular set of full measure. -/
@[expose] def flipResponseStmt : Prop :=
  ∀ (d : ℕ) (hd : 2 ≤ d) (i : Fin d),
    (Continuous (detector i) ∧ ∀ μ, detector i μ ∈ Icc (0 : ℝ) 1 ∧
      detector i μ ≤ 10 * gaussianFitDistance μ) ∧
    ∀ (cstar : ℝ) (hcstar : 0 < cstar),
    ∃ (g₀ : Ioc (0 : ℝ) (1 / 32)) (c C : ℝ), 0 < c ∧ 0 < C ∧
    ∀ (γ : ℝ) (hγ : 0 < γ ∧ γ ≤ g₀.1) (P : ProbabilityMeasure (ShellSequence d)),
      ShellLaw d γ cstar P →
      let hg : 0 < γ ∧ γ ≤ 1 / 32 := ⟨hγ.1, hγ.2.trans g₀.2.2⟩
      ∀ (A : Set (ShellSequence d)) (hA : A ⊆ OmegaReg d γ),
        MeasurableSet A → P.toMeasure A = 1 →
        ∀ (t : ℝ≥0) (ht : 0 < t) (m : ℤ),
          Interfaces.Gauss.isGaussianTimeScale (inviscidSpreadingLength hg hcstar t) m →
          let T := Real.sqrt (cstar / γ) * t / Real.rpow 3 ((2 - γ) * m)
          let k := (3 : ℝ) ^ m / inviscidSpreadingLength hg hcstar t
          signalScale T k ∧
          ∀ ν : Ioi (0 : ℝ), ν.1 ≤ Real.rpow 3 (γ * m) →
            c * Real.sqrt γ * (∫ j, min 1 |shellSignal i T k j| ∂P.toMeasure) ≤
              (∫ j : A, detector i (rescaledTimeLaw hg hcstar t ht
                (livePathLawFor hd hg ⟨j.1, hA j.2⟩ ν 0))
                ∂(P.toMeasure.comap ((↑) : A → ShellSequence d))) +
                C * γ * gaussianLogScale γ ^ (d + 11)

/-- Standard heat law at time one in the spreading coordinates. -/
@[expose] def normal (d : ℕ) : ProbabilityMeasure (Vec d) :=
  gaussianLaw (0 : Vec d) (Matrix.diagonal (fun _ => 2))
    (Matrix.PosSemidef.diagonal (fun _ => by norm_num))

/-- Dyadic part. The factor involving `max p ℓ` is equivalent up to
`√2` to the one involving `p + ℓ`. There is no upper cutoff on `p`. -/
@[expose] def dyadicStmt : Prop :=
  ∀ (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ) (hcstar : 0 < cstar),
    ∃ (g₀ : Ioc (0 : ℝ) (1 / 32)) (C : ℝ), 0 < C ∧
    ∀ (γ : ℝ) (hγ : 0 < γ ∧ γ ≤ g₀.1) (P : ProbabilityMeasure (ShellSequence d)),
      ShellLaw d γ cstar P →
      let hg : 0 < γ ∧ γ ≤ 1 / 32 := ⟨hγ.1, hγ.2.trans g₀.2.2⟩
      ∀ (t : ℝ≥0) (ht : 0 < t) (m : ℤ),
        Interfaces.Gauss.isGaussianTimeScale (inviscidSpreadingLength hg hcstar t) m →
        ∀ ν : Ioi (0 : ℝ), ν.1 ≤ Real.rpow 3 (γ * m) →
        ∀ p : ℝ, 1 ≤ p →
          ∃ E : Set (ShellSequence d), ∃ hE : E ⊆ OmegaReg d γ,
            MeasurableSet E ∧ ENNReal.ofReal (1 - Real.exp (-p)) ≤ P.toMeasure E ∧
            ∀ j, ∀ hj : j ∈ E,
              boundedLipschitzDist (rescaledTimeLaw hg hcstar t ht
                (livePathLawFor hd hg ⟨j, hE hj⟩ ν 0)) (normal d) ≤
                C * Real.sqrt γ * gaussianLogScale γ ^ 4 * Real.sqrt (max p (gaussianLogScale γ))

end

end SpontaneousStochasticity.Sharp
