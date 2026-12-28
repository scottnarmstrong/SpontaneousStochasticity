module

public import SpontaneousStochasticity.UniformRates.Interfaces.Averages

/-! # Operator limits and the joint full event of convergence on closed cubes -/

public section

namespace SpontaneousStochasticity.UniformRates

open Algsuperdiff.Frozen.Assumptions Homogenization MeasureTheory Resolvent Set Pairing
open DivergenceFormProcess.Form ZeroTraceSobolev
open scoped ENNReal

variable {d : ℕ} [NeZero d] {γ : ℝ}

/-- The sum of the two operator norms of a difference, evaluated on the
full unit balls. For continuous outputs the closed-cube supremum equals
the essential supremum on the open cube. -/
@[expose] noncomputable def operatorDistance {d : ℕ} {Q : Set (Vec d)}
    (V W : KilledBoundedLoad Q → C(closure Q, ℝ))
    (S T : ScalarL2 Q → ScalarL2 Q) : ℝ≥0∞ :=
  (⨆ (f : UnitLoad Q) (x : closure Q), ENNReal.ofReal |V f.1 x - W f.1 x|) +
    ⨆ f : ScalarL2 Q, ⨆ _ : ‖f‖ ≤ 1, ENNReal.ofReal ‖S f - T f‖

/-- Two-viscosity estimate on a fixed cube at a fixed discount, simultaneously
for the forward and adjoint equations. -/
@[expose] def cubeCauchy (hd : 2 ≤ d) (hg : 0 < γ ∧ γ ≤ (1 : ℝ) / 32)
    (j : OmegaReg d γ) (z : Vec d) {r : ℝ} (hr : 0 < r) (lam : Ioi (0 : ℝ))
    (p : ℝ) : Prop :=
  let Q := openCube z r
  ∃ K : ℝ, 0 < K ∧ ∀ (b : Bool) (μ ν : Ioi (0 : ℝ)), μ ≤ ν → ν.1 ≤ 1 →
    let w := if b then killedNegateSample j else j
    let V (t : Ioi (0 : ℝ)) (f : KilledBoundedLoad Q) :=
      killedResolventRep hd hg w z hr t.2 lam.2.le f.1 f.2
    let S (t : Ioi (0 : ℝ)) (f : ScalarL2 Q) :=
      toL2 (killedResolvent hg w z r t.2 lam.2.le f)
    operatorDistance (V μ) (V ν) (S μ) (S ν) ≤ ENNReal.ofReal (K * ν.1 ^ p)

/-- The two realizations of each limit agree on bounded loads. The maps
into continuous functions have zero boundary values. The L² realizations
are adjoint and the sum of the two errors has the stated power. -/
@[expose] def cubeLimits (hd : 2 ≤ d) (hg : 0 < γ ∧ γ ≤ (1 : ℝ) / 32)
    (j : OmegaReg d γ) (z : Vec d) {r : ℝ} (hr : 0 < r) (lam : Ioi (0 : ℝ))
    (p : ℝ) : Prop :=
  let Q := openCube z r
  let m := volume.restrict Q
  letI : CompactSpace (closure Q) := isCompact_iff_compactSpace.mp
    (killed_openCube_domain z r).isBoundedDomain.isBounded.isCompact_closure
  ∃ (R : Bool → Lp ℝ ∞ m →L[ℝ] C(closure Q, ℝ))
    (T : Bool → ScalarL2 Q →L[ℝ] ScalarL2 Q) (K : ℝ), 0 < K ∧
    (∀ b f, ∀ x : closure Q, x.1 ∉ Q → R b f x = 0) ∧
    (∀ b (f : KilledBoundedLoad Q),
      T b f.1 =ᵐ[m] pairingClosedMapExtension (R b (f.2.toLp f.1))) ∧
    (∀ f g : ScalarL2 Q, inner ℝ (T false f) g = inner ℝ f (T true g)) ∧
    ∀ (b : Bool) (ν : Ioi (0 : ℝ)), ν.1 ≤ 1 →
      let w := if b then killedNegateSample j else j
      let V (f : KilledBoundedLoad Q) := killedResolventRep hd hg w z hr ν.2 lam.2.le f.1 f.2
      let S (f : ScalarL2 Q) := toL2 (killedResolvent hg w z r ν.2 lam.2.le f)
      operatorDistance V (fun f => R b (f.2.toLp f.1)) S (T b) ≤ ENNReal.ofReal (K * ν.1 ^ p)

/-- Proposition 7.3, the endpoint interpolation used for the difference
of a resolvent and its adjoint at two viscosities. -/
@[expose] def interpolationStmt : Prop :=
  ∀ (d : ℕ) (z : Vec d) (r : ℝ), 0 < r →
    let Q := openCube z r
    let m := volume.restrict Q
    ∀ (T : Bool → ScalarL2 Q →L[ℝ] ScalarL2 Q) (K : ℝ), 0 ≤ K →
      (∀ f g : ScalarL2 Q, inner ℝ (T false f) g = inner ℝ f (T true g)) →
      (∀ (b : Bool) (f : UnitLoad Q), eLpNorm (T b f.1.1) ∞ m ≤ ENNReal.ofReal K) →
      ∀ b, ‖T b‖ ≤ K

/-- Proposition 7.3, completion of the two operator families with the
same power on any fixed cube. -/
@[expose] def completionStmt : Prop :=
  ∀ (d : ℕ) [NeZero d] (hd : 2 ≤ d) (γ : ℝ) (hg : 0 < γ ∧ γ ≤ (1 : ℝ) / 32)
    (j : OmegaReg d γ) (z : Vec d) (r : ℝ) (hr : 0 < r) (lam : Ioi (0 : ℝ))
    (p : ℝ), 0 < p → cubeCauchy hd hg j z hr lam p → cubeLimits hd hg j z hr lam p

/-- Proposition 7.3, almost sure two-viscosity estimate on the side-three
cube at unit discount after summing the weighted dyadic oscillations. -/
@[expose] def unitCauchyStmt : Prop :=
  ∀ (d : ℕ) [NeZero d] (hd : 2 ≤ d) (cstar : ℝ) (hc : 0 < cstar)
    (κ : ℝ), isRateExponent d cstar hc κ →
    ∃ γ₀ : ℝ, 0 < γ₀ ∧ ∃ hcap : γ₀ ≤ 1 / 32,
      ∀ (γ : ℝ) (hg : 0 < γ) (hs : γ ≤ γ₀) (P : ProbabilityMeasure (ShellSequence d)),
        ShellLaw d γ cstar P →
          ∃ E : Set (ShellSequence d), MeasurableSet E ∧ P.toMeasure E = 1 ∧
            E ⊆ OmegaReg d γ ∧ ∀ j : OmegaReg d γ, j.1 ∈ E →
              cubeCauchy hd ⟨hg, hs.trans hcap⟩ j 0 zero_lt_three ⟨1, zero_lt_one⟩
                (κ / (4 * (d : ℝ)))

/-- Proposition 7.3, deterministic transfer from the unit discount on
the transformed sample. This includes the upper part of the viscosity
interval when the dilation increases viscosity. -/
@[expose] def transportStmt : Prop :=
  ∀ (d : ℕ) [NeZero d] (hd : 2 ≤ d) (γ : ℝ) (hg : 0 < γ ∧ γ ≤ (1 : ℝ) / 32)
    (j : OmegaReg d γ) (M : ℤ) (z : Vec d) (p : ℝ), 0 < p →
      let w := Gauge.dilateOmegaReg (M - 1) (Gauge.translateOmegaReg z j)
      cubeCauchy hd hg w 0 zero_lt_three ⟨1, zero_lt_one⟩ p →
      ∀ lam : Ioi (0 : ℝ), cubeCauchy hd hg j z (zpow_pos zero_lt_three M) lam p

/-- Proposition 7.3. On a common full event, every lattice cube and every
positive discount have adjoint limits with the L∞ and L² operator rates
given by the exponent of Proposition 2.5 divided by four times the dimension. -/
@[expose] def closedCubeStmt : Prop :=
  ∀ (d : ℕ) (cstar : ℝ) (hd : 2 ≤ d) (hc : 0 < cstar),
    letI : NeZero d := ⟨Nat.ne_of_gt (lt_of_lt_of_le Nat.zero_lt_two hd)⟩
    ∀ κ : ℝ, isRateExponent d cstar hc κ →
    ∃ γ₀ : ℝ, 0 < γ₀ ∧ ∃ hcap : γ₀ ≤ 1 / 32,
      ∀ (γ : ℝ) (hg : 0 < γ) (hs : γ ≤ γ₀) (P : ProbabilityMeasure (ShellSequence d)),
        ShellLaw d γ cstar P →
          ∃ E : Set (ShellSequence d), MeasurableSet E ∧ P.toMeasure E = 1 ∧
            E ⊆ OmegaReg d γ ∧ ∀ j : OmegaReg d γ, j.1 ∈ E →
              ∀ (M : ℤ) (n : Fin d → ℤ) (lam : Ioi (0 : ℝ)),
                let z : Vec d := fun i => (3 : ℝ) ^ (M - 2) * (n i : ℝ)
                cubeLimits hd ⟨hg, hs.trans hcap⟩ j z (zpow_pos zero_lt_three M) lam
                  (κ / (4 * (d : ℝ)))

end SpontaneousStochasticity.UniformRates
