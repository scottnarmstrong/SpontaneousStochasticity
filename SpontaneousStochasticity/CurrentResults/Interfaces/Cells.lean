module

public import SpontaneousStochasticity.Cellprob.CostStationarity
public import SpontaneousStochasticity.Cellprob.Factors
public import SpontaneousStochasticity.Statements.Defs.CurrentEnergy
public import SpontaneousStochasticity.Statements.Defs.HasSobolevNormLE
public import SpontaneousStochasticity.Statements.Defs.TriadicCube
public import SpontaneousStochasticity.Statements.Defs.Yaglom.PosReal

/-! # Mean gradients on translated cells and the uniform local gradient estimate -/

@[expose] public section

namespace SpontaneousStochasticity.CurrentResults

open Filter Homogenization MeasureTheory TopologicalSpace Yaglom
open scoped Distributions ENNReal Topology

noncomputable section

variable {d : ℕ} {γ : ℝ}

/-- The open cell of integer scale m about an arbitrary centre. -/
def cell (z : Vec d) (m : ℤ) : Opens (Vec d) :=
  ⟨openCube z ((3 : ℝ) ^ m), isOpen_set_pi Set.finite_univ (fun _ _ => isOpen_Ioo)⟩

/-- Lemma 10.1. The energy coefficient is one. The second constant depends only on d.
All real centres and every regular sample are allowed, hence also the reversed stream. -/
def cellEstimateStmt : Prop :=
  ∀ d : ℕ, 2 ≤ d → ∃ C : ℝ, 0 ≤ C ∧
  ∀ (γ : ℝ) (hg : 0 < γ ∧ γ ≤ (1 : ℝ) / 32) (k : OmegaReg d γ)
    (ν : PosReal) (K a : ℝ), 1 ≤ K → 0 < a → a ≤ 1 / 2 →
  ∀ (z : Vec d) (m : ℤ),
    (∀ n : ℕ, ∀ Q ∈ descendantsAtDepth (originCube d m) n,
      Cellprob.cellCostAt hg k Q.scale (z + cubeCenter Q) ν ≤ K * cubeScaleFactor Q ^ (-a)) →
    let D := cell z m
    let r := (3 : ℝ) ^ m
    ∀ (v : H1Function (D : Set (Vec d))) (j : CurrentWithDivergence D),
      currentEnergy hg k ν v j < ⊤ ∧
      Real.sqrt (volume.real (D : Set (Vec d))) *
          ‖HilbertVec.ofVec (volumeAverageVec D v.grad)‖ ≤
        Real.sqrt K * r ^ (-a / 2) * Real.sqrt (currentEnergy hg k ν v j).toReal +
          C * K * r ^ (1 - a) * ‖j.1.2‖

/-- Descendants of side 3⁻ⁿ in the centred cube of side 3ᴹ. -/
def cellsAt (d : ℕ) (M : ℕ+) (n : ℕ) :=
  descendantsAtDepth (originCube d (M : ℤ)) (M.val + n)

/-- The numbers of the proof of Proposition 2.13, before proving finiteness.
The exponent uses the signed scale −n. -/
def dyadicBudget (hg : 0 < γ ∧ γ ≤ (1 : ℝ) / 32) (k : OmegaReg d γ)
    (a δ : ℝ) (i : ℕ) : ℝ≥0∞ :=
  2 + 2 * ⨆ (M : ℕ+) (n : ℕ) (Q : Homogenization.TriadicCube d) (_ : Q ∈ cellsAt d M n)
    (rev : Bool), ENNReal.ofReal ((3 : ℝ) ^ (-a * n - δ * M.val) *
      Cellprob.cellCostAt hg (if rev then Gauge.negateOmegaReg k else k) Q.scale (cubeCenter Q)
        (Cellprob.cellDyadicViscosity i))

/-- The factor is at least one, finite, bounded along a subsequence and at most quadratic. -/
def GoodFactors (K : ℕ → ℝ≥0∞) : Prop :=
  (∀ i, 1 ≤ K i ∧ K i < ⊤) ∧ liminf K atTop < ⊤ ∧
    (⨆ i : ℕ, K i / (1 + (i : ℝ≥0∞)) ^ 2) < ⊤

/-- Cost bounds are needed only on unit and smaller cells, including the unit cells. -/
def CellControl (hg : 0 < γ ∧ γ ≤ (1 : ℝ) / 32) (k : OmegaReg d γ)
    (ν : PosReal) (M : ℕ+) (K a : ℝ) : Prop :=
  ∀ n : ℕ, ∀ Q ∈ cellsAt d M n,
    Cellprob.cellCostAt hg k Q.scale (cubeCenter Q) ν ≤ K * cubeScaleFactor Q ^ (-a)

/-- A single event for every exponent pair and all dyadic intervals in Proposition 2.13. -/
def gradientFactorsStmt : Prop :=
  ∀ d : ℕ, 2 ≤ d → ∀ c : ℝ, 0 < c →
  ∃ g : {x : ℝ // 0 < x ∧ x ≤ 1 / 32},
    ∀ (γ : ℝ) (h : 0 < γ ∧ γ ≤ g.1) (P : ProbabilityMeasure (ShellSequence d)),
    ShellLaw d γ c P →
    let hg := And.intro h.1 (h.2.trans g.2.2)
    ∃ B : Set (ShellSequence d), MeasurableSet B ∧ P.toMeasure B = 1 ∧ B ⊆ OmegaReg d γ ∧
      ∀ k : OmegaReg d γ, k.1 ∈ B → ∀ a δ : ℝ, γ < a → a ≤ 1 / 2 → 0 < δ →
        let K := dyadicBudget hg k a δ
        GoodFactors K ∧
        ∀ (i : ℕ) (ν : PosReal), (2 : ℝ) ^ (-((i : ℤ) + 1)) ≤ ν.1 →
          ν.1 ≤ (2 : ℝ) ^ (-(i : ℤ)) → ∀ (rev : Bool) (M : ℕ+),
          CellControl hg (if rev then Gauge.negateOmegaReg k else k) ν M
            ((3 : ℝ) ^ (δ * M.val) * (K i).toReal) a

/-- The unnormalized energy with both norms restricted to U, allowing the empty union. -/
def energyOn (hg : 0 < γ ∧ γ ≤ (1 : ℝ) / 32) (k : OmegaReg d γ)
    (ν : PosReal) {D : Opens (Vec d)} (v : H1Function (D : Set (Vec d)))
    (j : CurrentWithDivergence D) (U : Set (Vec d)) : ℝ≥0∞ :=
  ENNReal.ofReal ν.1 * eLpNorm (fun x => WithLp.toLp 2 (v.grad x)) 2 (volume.restrict U) ^ 2 +
    (ENNReal.ofReal ν.1)⁻¹ * eLpNorm (currentResidual hg k v j) 2 (volume.restrict U) ^ 2

/-- The two inequalities of Proposition 2.13 with constants for the cell sum and each order. -/
def GradientBounds (hg : 0 < γ ∧ γ ≤ (1 : ℝ) / 32) (k : OmegaReg d γ)
    (ν : PosReal) (M : ℕ+) (K a A : ℝ) (B : ℝ → ℝ) : Prop :=
  let D := triadicCube d M
  ∀ (v : H1Function (D : Set (Vec d))) (j : CurrentWithDivergence D),
    currentEnergy hg k ν v j < ⊤ ∧
    (∀ (n : ℕ) (S : Finset (Homogenization.TriadicCube d)), S ⊆ cellsAt d M n →
      let U := ⋃ Q ∈ S, openCubeSet Q
      let r := (3 : ℝ) ^ (-(n : ℤ))
      let E := energyOn hg k ν v j U
      let W := eLpNorm (⇑j.1.2) 2 (volume.restrict U)
      E < ⊤ ∧ W < ⊤ ∧
        Real.sqrt (∑ Q ∈ S, cubeVolume Q *
          ‖HilbertVec.ofVec (volumeAverageVec (openCubeSet Q) v.grad)‖ ^ 2) ≤
          A * (Real.sqrt K * r ^ (-a / 2) * Real.sqrt E.toReal +
            K * r ^ (1 - a) * W.toReal)) ∧
    ∀ s : ℝ, 0 < s → s < 1 - a / 2 →
      ∃ b : Fin d → ℝ,
        (∀ l, HasSobolevNormLE (s - 1)
          ((D : Set (Vec d)).indicator (fun x => v.grad x l)) (b l)) ∧
        Real.sqrt (∑ l, b l ^ 2) ≤
          B s * (Real.sqrt K * Real.sqrt (currentEnergy hg k ν v j).toReal + K * ‖j.1.2‖)

/-- Deterministic part of Proposition 2.13, starting the telescope at unit side length. -/
def gradientBoundsStmt : Prop :=
  ∀ d : ℕ, 2 ≤ d → ∀ a : ℝ, 0 < a → a ≤ 1 / 2 →
  ∃ (A : ℝ) (B : ℝ → ℝ), 0 ≤ A ∧ (∀ s, 0 ≤ B s) ∧
    ∀ (γ : ℝ) (hg : 0 < γ ∧ γ ≤ (1 : ℝ) / 32) (k : OmegaReg d γ)
      (ν : PosReal) (M : ℕ+) (K : ℝ), 1 ≤ K → CellControl hg k ν M K a →
        GradientBounds hg k ν M K a A B

/-- Proposition 2.13. One sequence controls both signs, all cubes and all tests.
The dimensional constants are chosen before the model parameters. -/
def localGradientStmt : Prop :=
  ∀ d : ℕ, 2 ≤ d →
  ∃ (A : ℝ → ℝ) (B : ℝ → ℝ → ℝ), (∀ a, 0 ≤ A a) ∧ (∀ a s, 0 ≤ B a s) ∧
  ∀ c : ℝ, 0 < c → ∃ g : {x : ℝ // 0 < x ∧ x ≤ 1 / 32},
    ∀ (γ : ℝ) (h : 0 < γ ∧ γ ≤ g.1) (P : ProbabilityMeasure (ShellSequence d)),
    ShellLaw d γ c P →
    let hg := And.intro h.1 (h.2.trans g.2.2)
    ∃ E : Set (ShellSequence d), MeasurableSet E ∧ P.toMeasure E = 1 ∧ E ⊆ OmegaReg d γ ∧
      ∀ k : OmegaReg d γ, k.1 ∈ E → ∀ a δ : ℝ, γ < a → a ≤ 1 / 2 → 0 < δ →
        ∃ K : ℕ → ℝ≥0∞, K = dyadicBudget hg k a δ ∧ GoodFactors K ∧
        ∀ (i : ℕ) (ν : PosReal), (2 : ℝ) ^ (-((i : ℤ) + 1)) ≤ ν.1 →
          ν.1 ≤ (2 : ℝ) ^ (-(i : ℤ)) → ∀ (rev : Bool) (M : ℕ+),
          GradientBounds hg (if rev then Gauge.negateOmegaReg k else k) ν M
            ((3 : ℝ) ^ (δ * M.val) * (K i).toReal) a (A a) (B a)

end

end SpontaneousStochasticity.CurrentResults
