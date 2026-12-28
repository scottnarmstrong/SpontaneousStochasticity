module

public import SpontaneousStochasticity.UniformRates.Interfaces.Rates
public import SpontaneousStochasticity.Pairing.ClosedMapL2
public import SpontaneousStochasticity.Classical.CubeGeometry

/-! # The fixed-viscosity estimate and averages in logarithmic viscosity -/

public section

namespace SpontaneousStochasticity.UniformRates

open Algsuperdiff.Frozen.Assumptions Homogenization MeasureTheory Resolvent Set Pairing
open scoped ENNReal

variable {d : ℕ} [NeZero d] {γ : ℝ}

/-- The depth in Proposition 2.2 at exponent one half on the side-three cube,
with the parameters of the same regularity theorem as the sensitivity estimate. -/
@[expose] noncomputable def halfDepth {cstar : ℝ} (hc : 0 < cstar)
    {P : ProbabilityMeasure (ShellSequence d)} (hP : ShellLaw d γ cstar P)
    (ν : Ioi (0 : ℝ)) : ShellSequence d → ℕ :=
  let h := CutoffRegularity.cutoff_regularity d cstar hc
  CutoffRegularity.literalCutoffDepth hP ν h.choose_spec.choose (1 / 2) h.choose 1 0

/-- Supremum norm plus the Euclidean half-Hölder seminorm. -/
@[expose] noncomputable def halfSize {d : ℕ} {Q : Set (Vec d)} (v : C(closure Q, ℝ)) :
    ℝ≥0∞ :=
  (⨆ x : closure Q, ENNReal.ofReal |v x|) +
    pairingHolderSeminormOn (closure Q) (1 / 2) (pairingClosedMapExtension v)

/-- Lemma 7.2. At each positive viscosity one event suffices for both signs,
every positive discount and every bounded load. The same depth occurs in
the pathwise estimate and the exponential moment. -/
@[expose] def holderMomentsStmt : Prop :=
  ∀ (d : ℕ) (cstar : ℝ) (hd : 2 ≤ d) (hc : 0 < cstar),
    letI : NeZero d := ⟨Nat.ne_of_gt (lt_of_lt_of_le Nat.zero_lt_two hd)⟩
    ∃ C γ₀ : ℝ, 0 < C ∧ 0 < γ₀ ∧ ∃ hcap : γ₀ ≤ 1 / 32,
      ∀ (γ : ℝ) (hg : 0 < γ) (hs : γ ≤ γ₀)
        (P : ProbabilityMeasure (ShellSequence d)) (hP : ShellLaw d γ cstar P)
        (ν : Ioi (0 : ℝ)),
        let X := halfDepth hc hP ν
        let Q := openCube (0 : Vec d) 3
        Measurable X ∧
        (∫⁻ j, ENNReal.ofReal ((3 : ℝ) ^ (2 * (d : ℝ) * (X j : ℝ))) ∂P.toMeasure) ≤
          ENNReal.ofReal C ∧
        ∀ᵐ j ∂P.toMeasure, ∃ hj : j ∈ OmegaReg d γ,
          ∀ (adjoint : Bool) (lam : Ioi (0 : ℝ)) (f : KilledBoundedLoad Q),
            let w := if adjoint then killedNegateSample ⟨j, hj⟩ else ⟨j, hj⟩
            let v := killedResolventRep hd ⟨hg, hs.trans hcap⟩ w 0 zero_lt_three
              ν.2 lam.2.le f.1 f.2
            halfSize v ≤
              ENNReal.ofReal (C * (1 + lam.1⁻¹) * (3 : ℝ) ^ ((X j : ℝ) / 4)) *
                eLpNorm f.1 ∞ (volume.restrict Q)

/-- Both signed resolvents on the side-three cube at unit discount,
extended by zero off the regular event. -/
@[expose] noncomputable def unitRep (hd : 2 ≤ d) (hg : 0 < γ ∧ γ ≤ (1 : ℝ) / 32)
    (j : ShellSequence d) (b : Bool) (ν : Ioi (0 : ℝ))
    (f : UnitLoad (openCube (0 : Vec d) 3)) : C(closure (openCube (0 : Vec d) 3), ℝ) :=
  killedExtendRegular (fun p : OmegaReg d γ × Unit =>
    killedResolventRep hd hg (if b then killedNegateSample p.1 else p.1)
      0 zero_lt_three ν.2 zero_le_one f.1.1 f.1.2) (j, ())

/-- The viscosity corresponding to a time on the logarithmic scale. -/
@[expose] noncomputable def logViscosity (a : Ioi (0 : ℝ)) (t : ℝ) : Ioi (0 : ℝ) :=
  ⟨a.1 * (2 : ℝ) ^ (-t), mul_pos a.2 (Real.rpow_pos_of_pos (by norm_num) _)⟩

/-- One plus the largest signed half-Hölder size on the unit ball. -/
@[expose] noncomputable def holderEnvelope (hd : 2 ≤ d)
    (hg : 0 < γ ∧ γ ≤ (1 : ℝ) / 32) (ν : Ioi (0 : ℝ)) (j : ShellSequence d) : ℝ≥0∞ :=
  1 + ⨆ (b : Bool) (f : UnitLoad (openCube (0 : Vec d) 3)), halfSize (unitRep hd hg j b ν f)

/-- The L^(8d) norm of the Hölder envelope in logarithmic viscosity. -/
@[expose] noncomputable def logAverage (hd : 2 ≤ d)
    (hg : 0 < γ ∧ γ ≤ (1 : ℝ) / 32) (a : Ioi (0 : ℝ)) (j : ShellSequence d) : ℝ≥0∞ :=
  (∫⁻ t in Icc (0 : ℝ) 1, holderEnvelope hd hg (logViscosity a t) j ^ (8 * d : ℕ)) ^
    (1 / (8 * (d : ℝ)) : ℝ)

/-- The two-sign L∞ operator oscillation on one dyadic interval. -/
@[expose] noncomputable def dyadicOscillation (hd : 2 ≤ d)
    (hg : 0 < γ ∧ γ ≤ (1 : ℝ) / 32) (a : Ioi (0 : ℝ)) (j : ShellSequence d) : ℝ≥0∞ :=
  let Q := openCube (0 : Vec d) 3
  ⨆ (μ : Ioi (0 : ℝ)) (ν : Ioi (0 : ℝ)), ⨆ _ : μ.1 ∈ Icc (a.1 / 2) a.1,
    ⨆ _ : ν.1 ∈ Icc (a.1 / 2) a.1, ⨆ (b : Bool) (f : UnitLoad Q) (x : closure Q),
      ENNReal.ofReal |unitRep hd hg j b μ f x - unitRep hd hg j b ν f x|

/-- Countable reduction for the random suprema in Propositions 2.5 and 7.3. -/
@[expose] def supremaMeasurableStmt : Prop :=
  ∀ (d : ℕ) [NeZero d] (hd : 2 ≤ d) (γ : ℝ) (hg : 0 < γ ∧ γ ≤ (1 : ℝ) / 32),
    (∀ (M : ℕ+) (lam : Ioi (0 : ℝ)),
      Measurable (fun p : ShellSequence d × Ioi (0 : ℝ) => gradientSup hg M lam p.2 p.1) ∧
      ∀ ν : Ioi (0 : ℝ), Measurable (resolventSup (d := d) hg M lam ν)) ∧
    Measurable (fun p : ShellSequence d × Ioi (0 : ℝ) => holderEnvelope hd hg p.2 p.1) ∧
    ∀ a : Ioi (0 : ℝ), Measurable (dyadicOscillation hd hg a)

/-- Proposition 7.3, comparison with clipped spatial means at every
viscosity in the interval by averaging over short intervals of log viscosity. -/
@[expose] def logMeansStmt : Prop :=
  ∀ (d : ℕ) [NeZero d] (hd : 2 ≤ d), ∃ C : ℝ, 0 < C ∧
    ∀ (γ : ℝ) (hg : 0 < γ ∧ γ ≤ (1 : ℝ) / 32) (a : Ioi (0 : ℝ)), a.1 ≤ 1 →
    ∀ (j : OmegaReg d γ) (b : Bool) (s : ℝ), s ∈ Icc (0 : ℝ) 1 →
    ∀ r : ℝ, 0 < r → r ≤ 1 →
      let Q := openCube (0 : Vec d) 3
      ∀ (f : UnitLoad Q) (x : closure Q),
        let W := Classical.truncatedOpenCube 0 x.1 3 (2 * r)
        let v := unitRep hd hg j.1 b (logViscosity a s) f
        let m := (volume W).toReal⁻¹ * ∫ y in W, pairingClosedMapExtension v y
        ENNReal.ofReal |v x - m| ≤ ENNReal.ofReal (C * r ^ (3 / 8 : ℝ)) * logAverage hd hg a j.1

/-- Proposition 7.3, expected operator oscillation on a dyadic interval
before passing to the almost sure rate. -/
@[expose] def dyadicRateStmt : Prop :=
  ∀ (d : ℕ) [NeZero d] (hd : 2 ≤ d) (cstar : ℝ) (hc : 0 < cstar)
    (κ : ℝ), isRateExponent d cstar hc κ →
    ∃ γ₀ : ℝ, 0 < γ₀ ∧ ∃ hcap : γ₀ ≤ 1 / 32,
      ∀ (γ : ℝ) (hg : 0 < γ) (hs : γ ≤ γ₀), ∃ C : ℝ, 0 < C ∧
      ∀ (P : ProbabilityMeasure (ShellSequence d)), ShellLaw d γ cstar P →
      ∀ a : Ioi (0 : ℝ), a.1 ≤ 1 →
        (∫⁻ j, dyadicOscillation hd ⟨hg, hs.trans hcap⟩ a j ∂P.toMeasure) ≤
          ENNReal.ofReal (C * a.1 ^ (3 * κ / (8 * (d : ℝ) + 3)))

end SpontaneousStochasticity.UniformRates
