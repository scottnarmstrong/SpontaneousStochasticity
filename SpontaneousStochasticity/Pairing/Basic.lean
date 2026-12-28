module

public import SpontaneousStochasticity.Statements.Defs.OpenCube
public import Algsuperdiff.Section4.Support.Dirichlet
public import Algsuperdiff.StochasticProcess.Common.Regularity.Ported.Carrier
public import Mathlib.Topology.ContinuousMap.Compact

/-! # The normalized local forward–adjoint pairing -/

public section

namespace SpontaneousStochasticity.Pairing

open Algsuperdiff.Section4.Support Homogenization MeasureTheory Set
open scoped ENNReal

variable {d : ℕ}

/-- The Hölder seminorm with Euclidean distance on the domain. The range is
given its norm, and vector loads use the Euclidean Hilbert carrier. -/
@[expose] noncomputable def pairingHolderSeminormOn {E : Type*} [NormedAddCommGroup E]
    (U : Set (Vec d)) (α : ℝ) (f : Vec d → E) : ℝ≥0∞ :=
  ⨆ x ∈ U, ⨆ y ∈ U, ⨆ _ : x ≠ y, ENNReal.ofReal (‖f x - f y‖ / euclideanDist x y ^ α)

/-- The normalized Hölder size of a solution and its divergence load. -/
@[expose] noncomputable def holderPairNorm (r : ℤ) (β s : ℝ) (U : Set (Vec d))
    (u : Vec d → ℝ) (F : Vec d → Vec d) : ℝ≥0∞ :=
  ENNReal.ofReal ((3 : ℝ) ^ (-β * (r : ℝ))) * pairingHolderSeminormOn U (1 - β) u +
    ENNReal.ofReal (s⁻¹ * (3 : ℝ) ^ ((1 - β) * (r : ℝ))) *
      pairingHolderSeminormOn U (1 - β) (HilbertVec.ofVec ∘ F)

/-- A skew coefficient continuous up to the boundary. -/
abbrev PairingSkewField (U : Set (Vec d)) :=
  {k : C(closure U, Mat d) // ∀ x, matTranspose (k x) = -k x}

/-- Extend the closed-cube skew coefficient by zero off its carrier. -/
@[expose] noncomputable def pairingSkewExtension {U : Set (Vec d)}
    (k : PairingSkewField U) (x : Vec d) : Mat d := by
  classical
  exact if hx : x ∈ closure U then k.1 ⟨x, hx⟩ else 0

/-- One of the two solution/load classes. Apply this definition to the signed
skew coefficient for the desired equation. -/
@[expose] def IsLocalPairingSolution (r : ℤ) (β ν s : ℝ) {U : Set (Vec d)}
    (k : PairingSkewField U) (u : H1Function U) (F : Vec d → Vec d) : Prop :=
  ContinuousOn u.toFun (closure U) ∧ ContinuousOn F (closure U) ∧
    holderPairNorm r β s U u.toFun F ≤ 1 ∧
    IsDivFormWeakSolutionOn (fun x => ν • (1 : Mat d) + pairingSkewExtension k x) U u F

/-- The Hölder-normalized solutions with their loads. -/
abbrev LocalPairingSolution (r : ℤ) (β ν s : ℝ) {U : Set (Vec d)} (k : PairingSkewField U) :=
  {p : H1Function U × (Vec d → Vec d) // IsLocalPairingSolution r β ν s k p.1 p.2}

/-- Negate the skew term to pass from the forward to the adjoint coefficient. -/
@[expose] def pairingAdjoint {U : Set (Vec d)} (k : PairingSkewField U) :
    PairingSkewField U :=
  ⟨-k.1, fun x => by
    change matTranspose (- k.1 x) = -(- k.1 x)
    ext i j
    have h := congrFun (congrFun (k.2 x) i) j
    change k.1 x j i = -k.1 x i j at h
    change -k.1 x j i = -(-k.1 x i j)
    rw [h]⟩

/-- The original $C_c^1(Q)$ tests with their scaled Euclidean gradient norm. -/
@[expose] def IsLocalPairingTest (r : ℤ) (Q : Set (Vec d)) (φ : Vec d → ℝ) : Prop :=
  ContDiff ℝ 1 φ ∧ HasCompactSupport φ ∧ tsupport φ ⊆ Q ∧
    (⨆ x : Vec d, ENNReal.ofReal |φ x|) +
      ENNReal.ofReal ((3 : ℝ) ^ r) *
        (⨆ x : Vec d, ENNReal.ofReal (euclideanNorm (fun i => fderiv ℝ φ x (basisVec i)))) ≤ 1

/-- The local tests in the topology of uniform convergence on the closed
inner cube. Each has a compactly supported $C^1$ extension as above. -/
@[expose] def localPairingTests (r : ℤ) (Q : Set (Vec d)) : Set C(closure Q, ℝ) :=
  {g | ∃ φ, IsLocalPairingTest r Q φ ∧ ∀ x : closure Q, g x = φ x.1}

/-- Extend a test outside the closed cube. The pairing uses it only on the inner cube. -/
@[expose] noncomputable def pairingTestExtension {Q : Set (Vec d)}
    (φ : C(closure Q, ℝ)) (x : Vec d) : ℝ := by
  classical
  exact if hx : x ∈ closure Q then φ ⟨x, hx⟩ else 0

/-- The weighted, volume-normalized objective for a single pair and test. -/
@[expose] noncomputable def localPairingObjective (ν s : ℝ) (Q : Set (Vec d))
    {U : Set (Vec d)} (φ : C(closure Q, ℝ)) (u v : H1Function U) : ℝ≥0∞ :=
  ENNReal.ofReal ((ν / s) * |(volume Q).toReal⁻¹ *
    ∫ x in Q, pairingTestExtension φ x * vecDot (u.grad x) (v.grad x)|)

/-- The score with the test held fixed. -/
@[expose] noncomputable def localPairingFixedTest (r : ℤ) (β ν s : ℝ) (z : Vec d)
    (k : PairingSkewField (openCube z ((3 : ℝ) ^ (r + 1))))
    (φ : C(closure (openCube z ((3 : ℝ) ^ r)), ℝ)) : ℝ≥0∞ :=
  ⨆ (u : LocalPairingSolution r β ν s k) (v : LocalPairingSolution r β ν s (pairingAdjoint k)),
    localPairingObjective ν s (openCube z ((3 : ℝ) ^ r)) φ u.1.1 v.1.1

/-- The score over all admissible tests, forward solutions, and adjoint solutions. -/
@[expose] noncomputable def localPairingScore (r : ℤ) (β ν s : ℝ) (z : Vec d)
    (k : PairingSkewField (openCube z ((3 : ℝ) ^ (r + 1)))) : ℝ≥0∞ :=
  ⨆ φ : localPairingTests r (openCube z ((3 : ℝ) ^ r)), localPairingFixedTest r β ν s z k φ.1

end SpontaneousStochasticity.Pairing
