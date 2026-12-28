module

public import SpontaneousStochasticity.Resolvent.Killed.BoundedCoefficient
public import SpontaneousStochasticity.Pairing.ClosedMapL2
public import Mathlib.Analysis.Matrix.Normed

/-! # Boundary continuity for essentially bounded measurable skew fields -/

public section

namespace SpontaneousStochasticity.UniformRates

open Homogenization MeasureTheory Resolvent Set Pairing
open DivergenceFormProcess.Form ZeroTraceSobolev
open scoped ENNReal Matrix.Norms.Elementwise

variable {d : ℕ} {Q : Set (Vec d)}

/-- The zero-discount weak equation with a scalar and a divergence load. -/
@[expose] def solvesDirichlet (ν : ℝ) (k : CoeffField d)
    (f : ScalarL2 Q) (G : HilbertVectorL2 Q) (u : ZeroTraceSobolev Q) : Prop :=
  ∀ v : ZeroTraceSobolev Q,
    coefficientPairing (fun x => ν • (1 : Mat d) + k x) Q (gradient u) (gradient v) =
      inner ℝ f (toL2 v) - inner ℝ G (gradient v)

/-- Local level energy inequality for Lemma 3.6. For cubes meeting the
boundary the truncation level must be nonnegative. On an interior cube
both signs allow every level. -/
@[expose] def levelEnergyStmt : Prop :=
  ∀ d : ℕ, 2 ≤ d → ∀ B : ℝ, 0 ≤ B →
    ∃ C : ℝ, 0 < C ∧ ∀ (z : Vec d) (L : ℝ), 0 < L →
      let Q := openCube z L
      ∀ k : CoeffField d, MemLp k ∞ (volume.restrict Q) →
        (∀ᵐ x ∂volume.restrict Q, matTranspose (k x) = -k x ∧ ‖k x‖ ≤ B) →
      ∀ (G : HilbertVectorL2 Q) (A : ℝ), 0 ≤ A →
        (∀ᵐ x ∂volume.restrict Q, ‖G x‖ ≤ A) →
      ∀ u : ZeroTraceSobolev Q, solvesDirichlet 1 k 0 G u →
      ∀ (x : Vec d) (R : ℝ), 0 < R →
        let W := openCube x R
        ∃ v : H1Function W, Measurable v.toFun ∧
          v.toFun =ᵐ[volume.restrict W] Q.indicator (fun y => toL2 u y) ∧
          ∀ (b : Bool) (t : ℝ), (0 ≤ t ∨ W ⊆ Q) →
            let w (y : Vec d) := if b then -v.toFun y else v.toFun y
            let E := {y | t < w y}
            ∀ r : ℝ, 0 < r → r < R →
              (∫ y in openCube x r ∩ E, vecNormSq (v.grad y)) ≤
                C * ((R - r)⁻¹ ^ 2 * (∫ y in W, (max (w y - t) 0) ^ 2) +
                  A ^ 2 * (volume (W ∩ E)).toReal)

/-- One decrease of the oscillation for Lemma 3.6. After division by the
viscosity the symmetric part is the identity. Intervals enclose the zero
extension almost everywhere, including at a face or corner. -/
@[expose] def oscillationStmt : Prop :=
  ∀ d : ℕ, 2 ≤ d → ∀ B : ℝ, 0 ≤ B →
    ∃ θ C : ℝ, θ ∈ Ioo (0 : ℝ) 1 ∧ 0 < C ∧
    ∀ (z : Vec d) (L : ℝ), 0 < L →
      let Q := openCube z L
      ∀ k : CoeffField d, MemLp k ∞ (volume.restrict Q) →
        (∀ᵐ x ∂volume.restrict Q, matTranspose (k x) = -k x ∧ ‖k x‖ ≤ B) →
      ∀ (G : HilbertVectorL2 Q) (A : ℝ), 0 ≤ A →
        (∀ᵐ x ∂volume.restrict Q, ‖G x‖ ≤ A) →
      ∀ u : ZeroTraceSobolev Q, solvesDirichlet 1 k 0 G u →
        let w := Q.indicator (fun x => toL2 u x)
        ∀ x ∈ closure Q, ∀ r : ℝ, 0 < r → r ≤ L →
          ∀ a b : ℝ, a ≤ b →
            (∀ᵐ y ∂volume.restrict (openCube x r), w y ∈ Icc a b) →
            ∃ a' b' : ℝ, a' ≤ b' ∧ b' - a' ≤ θ * (b - a) + C * r * A ∧
              ∀ᵐ y ∂volume.restrict (openCube x (r / 8)), w y ∈ Icc a' b'

/-- Lemma 3.6. Bounded scalar and vector loads give uniform boundary
Hölder control modulo constant skew matrices. For scalar data the
representatives are jointly continuous in positive viscosity and position
at every nonnegative discount. -/
@[expose] def cubeHolderStmt : Prop :=
  ∀ (d : ℕ) (hd : 2 ≤ d),
    letI : NeZero d := ⟨Nat.ne_of_gt (lt_of_lt_of_le Nat.zero_lt_two hd)⟩
    (∀ (ν₀ B L : ℝ), 0 < ν₀ → 0 < L →
      ∃ α C : ℝ, α ∈ Ioo (0 : ℝ) 1 ∧ 0 < C ∧
      ∀ (z : Vec d) (ν : ℝ), ν₀ ≤ ν →
        let Q := openCube z L
        let μ := volume.restrict Q
        ∀ k : CoeffField d, MemLp k ∞ μ →
          (∀ᵐ x ∂μ, matTranspose (k x) = -k x) →
          (∃ c : Mat d, matTranspose c = -c ∧ ∀ᵐ x ∂μ, ‖k x - c‖ ≤ B) →
        ∀ (f : ScalarL2 Q) (G : HilbertVectorL2 Q), MemLp f ∞ μ → MemLp G ∞ μ →
        ∀ u : ZeroTraceSobolev Q, solvesDirichlet ν k f G u →
          ∃ v : C(closure Q, ℝ), (∀ x : closure Q, x.1 ∉ Q → v x = 0) ∧
            toL2 u =ᵐ[μ] pairingClosedMapExtension v ∧
            (⨆ x : closure Q, ENNReal.ofReal |v x|) +
              pairingHolderSeminormOn (closure Q) α (pairingClosedMapExtension v) ≤
                ENNReal.ofReal C * (eLpNorm f ∞ μ + eLpNorm G ∞ μ)) ∧
    ∀ (z : Vec d) (L : ℝ), 0 < L →
      let Q := openCube z L
      let μ := volume.restrict Q
      ∀ (k : CoeffField d) (hk : MemLp k ∞ μ), (∀ᵐ x ∂μ, matTranspose (k x) = -k x) →
      ∀ (lam : ℝ) (hlam : 0 ≤ lam) (f : ScalarL2 Q), MemLp f ∞ μ →
        ∃ v : Ioi (0 : ℝ) → C(closure Q, ℝ),
          (∀ ν, ∀ x : closure Q, x.1 ∉ Q → v ν x = 0) ∧
          (∀ ν : Ioi (0 : ℝ),
            killedSkewResolventL2 (killed_openCube_domain z L) ν.2 hlam hk f =ᵐ[μ]
              pairingClosedMapExtension (v ν)) ∧
          Continuous (fun p : Ioi (0 : ℝ) × closure Q => v p.1 p.2)

end SpontaneousStochasticity.UniformRates
