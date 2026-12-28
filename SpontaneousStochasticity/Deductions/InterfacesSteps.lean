module

public import SpontaneousStochasticity.PathResults.Interfaces.Cubes
public import SpontaneousStochasticity.Interfaces.Exitlimit
public import SpontaneousStochasticity.Interfaces.Tailroot
public import SpontaneousStochasticity.Interfaces.Fixed
public import SpontaneousStochasticity.Endpoint.MollifierDerivative
public import Mathlib.Analysis.Distribution.Sobolev
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import SpontaneousStochasticity.Endpoint.Logarithmic
public import SpontaneousStochasticity.Endpoint.ScaleAlgebra

/-! # Exit thresholds, cutoff defects and critical commutators -/

public section

namespace SpontaneousStochasticity.Deductions

open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section5.Support Algsuperdiff.Section4.Support
open Homogenization MarkovProcess MeasureTheory Set PathResults Gauss Viscous
open scoped ENNReal NNReal

noncomputable section

/-- Propositions 3.10 and 7.10 and Lemmas 7.11, 9.3 and 9.4.
The same signed depth determines the translated viscous threshold, the
diffusive cube test and the lower limit at the origin. Every regular sample
with finite threshold admits the exit estimate for both signs. -/
def thresholdsStmt : Prop :=
  ∀ (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ) (hc : 0 < cstar),
    ∃ (g : Ioc (0 : ℝ) (1/32)) (p : ExitParameters) (c C A H : ℝ),
      0 < c ∧ 0 < C ∧ 1 ≤ A ∧ 0 < H ∧
    ∀ (γ : ℝ) (hγ : 0 < γ ∧ γ ≤ g.1) (P : ProbabilityMeasure (ShellSequence d))
      (hP : ShellLaw d γ cstar P),
      let hg : 0 < γ ∧ γ ≤ 1/32 := ⟨hγ.1, hγ.2.trans g.2.2⟩
      let ℓ := gaussianLogScale γ
      let u₀ := 48 * p.delta.1 ^ (-2 : ℤ)
      let S := threshold hP p
      exitEstimates hd hg hP p c C ∧
      (∀ (ν : Ioi (0 : ℝ)) (m : ℤ) (z : Vec d),
        Measurable (S ν m z) ∧ P.toMeasure.map (S ν m z) = P.toMeasure.map (S ν m 0) ∧
        P.toMeasure {j | j ∈ OmegaReg d γ ∧ S ν m z j < ⊤} = 1 ∧
        (∀ u : ℝ, u₀ ≤ u → P.toMeasure {j | ENNReal.ofReal u < S ν m z j} ≤
          ENNReal.ofReal (Real.exp (-(c * γ⁻¹ * ℓ ^ (-6 : ℤ) * u)))) ∧
        (∀ u : ℝ, 0 ≤ u → P.toMeasure {j | ENNReal.ofReal u < S ν m z j} ≤
          ENNReal.ofReal (C * Real.exp (-c * u))) ∧
        (∀ q : ℝ, 1 ≤ q → q ≤ c * γ⁻¹ * ℓ ^ (-6 : ℤ) →
          eLpNorm (fun j => (S ν m z j).toReal) (ENNReal.ofReal q) P.toMeasure ≤ ENNReal.ofReal C) ∧
        ∀ j : OmegaReg d γ, S ν m z j.1 < ⊤ → ∀ neg : Bool, ∀ L : Vec d → PathLaw d,
          IsViscousPathFamily hg (if neg then Gauge.negateOmegaReg j else j) ν L →
          ∀ t : ℝ≥0, 0 < t →
            let b := displacementMinScale ν.1 cstar γ t m
            S ν m z j.1 ≤ ENNReal.ofReal b →
            ∀ x ∈ openCube z ((3 : ℝ) ^ (m - 1)),
              (L x).toMeasure {w |
                ContinuousPath.exitTime (openCube z ((3 : ℝ) ^ m)) w ≤ (t : ℝ≥0∞)} ≤
                ENNReal.ofReal (Real.exp (-c * b))) ∧
      (∀ (viscous : OmegaReg d γ → Ioi (0 : ℝ) → Vec d → PathLaw d),
        (∀ j ν, IsViscousPathFamily hg j ν (viscous j ν)) →
        ∀ (A : Set (ShellSequence d)) (hAreg : A ⊆ OmegaReg d γ)
          (L : A → Vec d → PathLaw d) (hL : IsInviscidLimitFamily P viscous A hAreg L),
          let S₀ := fun (m : ℤ) (l : ℕ+) => S (Cellprob.cellDyadicViscosity l.val) m 0
          (∀ m l, S₀ m l = Interfaces.Event.centeredDyadicExitThreshold
            P hP p.delta p.reg p.injection p.tolerance m l) ∧
          P.toMeasure {j | j ∈ A ∧ ∀ m l, S₀ m l j < ⊤} = 1 ∧
          (∀ hMeas : @Measurable _ _ inferInstance (borel (PathLaw d)) (Function.uncurry L),
            let avg := annealedPathLaw P hL.2.1 hL.2.2.1 L hMeas
            ∀ (m : ℤ) (t : ℝ≥0), 0 < t →
              let scaledTime := Real.toNNReal (Real.rpow 3 ((2 - γ) * (m : ℝ)) * t)
              avg.toMeasure.map (fun w => w scaledTime) =
                avg.toMeasure.map (fun w => ((3 : ℝ) ^ m) • w t)) ∧
          ∀ (j : A) (m : ℤ) (t : ℝ≥0), 0 < t →
              let b := Interfaces.Exitlimit.inviscidExitExponent cstar γ m t
              Interfaces.Event.limitThresholdLiminf S₀ m j.1 < ENNReal.ofReal b →
              ∀ x ∈ openCube (0 : Vec d) ((3 : ℝ) ^ (m - 1)), ∀ (negative : Bool),
                let j' : A := if negative then ⟨ShellField.negateSequence j.1, (hL.1 j.1).2 j.2⟩ else j
                (L j' x).toMeasure
                  {w | ∃ s : ℝ≥0, s ≤ t ∧ Real.sqrt d * (3 : ℝ) ^ m < euclideanNorm (w s - x)} ≤
                    ENNReal.ofReal (Real.exp (-c * b))) ∧
      ∀ (ν : Ioi (0 : ℝ)), ν.1 ≤ 1 → ∀ n : ℤ,
        ∃ E, amplitude P γ C E ∧ greenEstimates hg hP ν n C E ∧
        ∀ t : ℝ≥0, 0 < t →
          let R := inviscidSpreadingLength hg hc t
          Interfaces.Gauss.isGaussianTimeScale R 0 →
          let a := R^2 / (t : ℝ)
          ∀ s : ℝ≥0, γ * (t : ℝ) / 2 ≤ s → s ≤ t → diffusiveSide γ A a s n →
          |(effectiveDiffusivity P hP n ν : ℝ) - a| ≤ H * Real.sqrt γ * ℓ * a ∧
          (∀ (z : Vec d) (j : OmegaReg d γ),
            S ν (n-1) z j.1 ≤ ENNReal.ofReal u₀ →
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
                (H * (E (signedShift z neg j) + Real.sqrt γ * ℓ) * ℓ * s)

/-- Proposition 4.8. For the cutoff and its transpose, the relative
ellipticity has bounded moments and the defect decays at a common rate.
The tail estimate starts at the cutoff itself. -/
def defectStmt : Prop :=
  ∀ (d : ℕ) [NeZero d], 2 ≤ d → ∀ cstar : ℝ, 0 < cstar →
    ∃ (g : Ioc (0 : ℝ) (1/32)) (α : Ioc (0 : ℝ) (1/384))
      (C c D : ℝ → ℝ), (∀ p, 1 ≤ p → 0 < C p) ∧ (∀ δ, 0 < δ → 0 < c δ ∧ 0 < D δ) ∧
    ∀ γ : ℝ, 0 < γ → γ ≤ g.1 → ∀ (P : ProbabilityMeasure (ShellSequence d))
      (hP : ShellLaw d γ cstar P) (r : ℤ) (ν : Ioi (0 : ℝ)) (adjoint : Bool)
      (n : ℤ), r ≤ n → ∀ z : Vec d,
      let hκ := Blocks.retainedShellSum_cutoff_isStationarySkewField hP r
      let a := if adjoint then Defect.finiteRangeCoeffFamily (Grad.stationarySkewField_neg hκ) ν
        else Defect.finiteRangeCoeffFamily hκ ν
      let σ := effectiveDiffusivity P hP r ν
      let Z := fun j => CoarseObservables.relativeCoarseEllipticity (originCube d n)
        (a (ShellField.translateSequence z j)) (1 / 32) σ
      let η := Interfaces.Defect.fixedCutoffDefect a σ n z
      let k := ((n - r : ℤ) : ℝ)
      let rate := (3 : ℝ) ^ (-α.1 * k)
      (∀ p : ℝ, 1 ≤ p →
        eLpNorm Z (ENNReal.ofReal p) P.toMeasure ≤ ENNReal.ofReal (C p) ∧
        eLpNorm η (ENNReal.ofReal p) P.toMeasure ≤ ENNReal.ofReal (C p * rate)) ∧
      ∀ δ : ℝ, 0 < δ → P.toMeasure {j | δ * rate < η j} ≤
        ENNReal.ofReal (D δ * Real.exp (-c δ * (3 : ℝ) ^ (c δ * k)))

section

open Endpoint Function TemperedDistribution LineDeriv FourierTransform
open scoped Distributions ContDiff SchwartzMap Matrix.Norms.Elementwise FourierTransform

variable (d : ℕ)

local notation "E" => EuclideanSpace ℝ (Fin d)
local notation "Y" => EuclideanSpace ℂ (Fin d)
local notation "L²" => Lp (α := E) ℂ 2 volume
local notation "ι₂" => Lp.toTemperedDistributionCLM ℂ (volume : Measure E) 2
local notation "B" => besselPotential E ℂ
local notation "e" i => EuclideanSpace.single (𝕜 := ℝ) i 1

/-- Lemma 10.8. For every smooth probability density supported in the unit
ball, the products of the two norms are summable with harmonic weights.
The product with each derivative is defined by Sobolev duality. -/
def commutatorStmt : Prop :=
  ∀ gamma : ℝ, 0 < gamma → gamma ≤ 1 →
  ∀ ι : E → ℝ, ContDiff ℝ ∞ ι → (∀ x, 0 ≤ ι x) →
    tsupport ι ⊆ Metric.closedBall 0 1 → (∫ x, ι x) = 1 →
    let K := fun (n : ℕ) (x : E) => (2 : ℝ) ^ (n*d) * ι ((2 : ℝ) ^ n • x)
    ∃ ψ : ℕ → E → 𝓢(E, ℂ), (∀ n x y, ψ n x y = (K n (x-y) : ℂ)) ∧
    ∀ (A : ℝ), 0 ≤ A → ∃ C : ℝ, 0 < C ∧
    ∀ (κ : E → Matrix (Fin d) (Fin d) ℝ), Measurable κ →
    (∃ M : ℝ, ∀ᵐ x ∂volume, ‖κ x‖ ≤ M) →
    (∀ l y, ‖y‖ ≤ (2 : ℝ)⁻¹ ^ l →
      ∀ᵐ x ∂volume, ‖κ (x - y) - κ x‖ ≤ A * endpointModulus gamma l) →
    ∃ b : E → Matrix (Fin d) (Fin d) ℝ, b =ᵐ[volume] κ ∧ Continuous b ∧
      ∀ (u : L²), MemLogarithmicEndpoint gamma u →
        let θ := 3 * gamma / 4
        ∃ (T : Fin d → Fin d → (L² →L[ℂ] L²))
          (J : Fin d → Fin d → 𝓢'(E, ℂ)) (z : Fin d → Fin d → L²),
          (∀ i j,
            B (-θ) (lineDerivOp (e j) (ι₂ u)) = ι₂ (z i j) ∧
            (∀ (f t g x : L²), B θ (ι₂ f) = ι₂ t →
              (∀ᵐ y ∂volume, g y = κ y i j • f y) → B θ (ι₂ g) = ι₂ x → T i j t = x) ∧
            B (-θ) (J i j) = ι₂ (ContinuousLinearMap.adjoint (T i j) (z i j))) ∧
          let g := fun (n : ℕ) (x : E) (i : Fin d) =>
            fderiv ℝ (fun w => ∫ y, K n (w - y) • u y) x (e i)
          let F := fun (n : ℕ) (x : E) => (WithLp.toLp 2 fun i =>
            (∑ j, J i j) (ψ n x) -
              ∑ j, b x i j • g n x j : Y)
          let G := fun (n : ℕ) (x : E) => (WithLp.toLp 2 (g n x) : Y)
          (∀ n, MemLp (F n) 2 volume ∧ MemLp (G n) 2 volume) ∧
          let term := fun n : ℕ => lpNorm (F n) 2 volume * lpNorm (G n) 2 volume / (1 + (n : ℝ))
          Summable term ∧ (∑' n, term n) ≤ C *
            (∫ ξ : E, endpointFourierWeight gamma ‖ξ‖ * ‖(𝓕 u) ξ‖ ^ 2)

end

end

end SpontaneousStochasticity.Deductions
