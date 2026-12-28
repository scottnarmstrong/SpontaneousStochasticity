module

public import SpontaneousStochasticity.PathResults.Interfaces.CubeEstimates
public import SpontaneousStochasticity.Statements.Defs.StoppedPotentialProcess
public import SpontaneousStochasticity.Statements.Defs.TriadicCube
public import SpontaneousStochasticity.Viscous.Exist.Occupation
public import SpontaneousStochasticity.Statements.Defs.IsViscousPathFamily
public import MarkovProcess.Feller.Semigroup
public import Mathlib.MeasureTheory.Measure.Tight
public import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
public import Mathlib.Probability.Martingale.Basic

/-! # Stopped occupations and selection of path laws -/

public section

namespace SpontaneousStochasticity.PathResults

open Filter Homogenization MarkovProcess MeasureTheory ProbabilityTheory Set TopologicalSpace Viscous
open scoped BoundedContinuousFunction NNReal ENNReal Distributions Topology

noncomputable section

variable {d : ℕ}

abbrev Family (d : ℕ) := Vec d → PathLaw d

/-- Borel path laws started at their parameter, with deterministic-time restart.
The equality of measures tests all bounded Borel future observations. -/
@[expose] def markovFamily (L : Family d) : Prop :=
  Measurable L ∧ (∀ x, (L x).toMeasure {w | w 0 = x} = 1) ∧
  ∀ (x : Vec d) (t : ℝ≥0) (A : Set (ContinuousPath (Vec d))),
    MeasurableSet[ContinuousPath.canonicalFiltration t] A →
    let μ := (L x).toMeasure.restrict A
    μ.map (ContinuousPath.shift t) = μ.bind (fun w => (L (w t)).toMeasure)

/-- The collection in Lemma 7.5 can include any other open cubes. -/
@[expose] def cubeCollection (S : Set (Opens (Vec d))) : Prop :=
  (∀ Q ∈ S, ∃ (z : Vec d) (r : ℝ), 0 < r ∧ (Q : Set (Vec d)) = openCube z r) ∧
  ∀ M : ℕ+, triadicCube d M ∈ S

/-- Discounted expected occupation before first exit. Used with positive
discounts and bounded smooth data, hence absolutely bounded on every path. -/
@[expose] def occupation (L : Family d) (Q : Opens (Vec d)) (a : ℝ)
    (f : 𝓓(Q, ℝ)) (x : Vec d) : ℝ :=
  ∫ w, occupationIntegral (Q : Set (Vec d)) a (⇑f) w ∂(L x).toMeasure

abbrev Potentials (d : ℕ) :=
  (Q : Opens (Vec d)) → ℝ → 𝓓(Q, ℝ) → Vec d → ℝ

/-- Hypotheses (a) and (b) of Lemma 7.5. The values of the proposed
limit outside the closed cubes have no role. -/
@[expose] def selectionData (S : Set (Opens (Vec d))) (V : ℕ → Family d)
    (U : Potentials d) : Prop :=
  cubeCollection S ∧ (∀ n, markovFamily (V n)) ∧
  (∀ K : Set (Vec d), IsCompact K →
    IsTightMeasureSet {μ | ∃ n, ∃ x ∈ K, μ = (V n x).toMeasure}) ∧
  ∀ Q ∈ S, ∀ a : ℝ, 0 < a → ∀ f : 𝓓(Q, ℝ),
    let B := closure (Q : Set (Vec d))
    (∀ n, ContinuousOn (occupation (V n) Q a f) B) ∧
      TendstoUniformlyOn (fun n => occupation (V n) Q a f) (U Q a f) atTop B

/-- A law starting at x solves the stopped tests if each potential has a
continuous zero extension giving the required canonical martingale. -/
@[expose] def solvesTests (U : Potentials d) (x : Vec d) (μ : PathLaw d) : Prop :=
  μ.toMeasure {w | w 0 = x} = 1 ∧
  ∀ M : ℕ+, x ∈ (triadicCube d M : Set (Vec d)) → ∀ a : ℝ, 0 < a →
    ∀ f : 𝓓(triadicCube d M, ℝ),
      let Q := triadicCube d M
      ∃ v : C(Vec d, ℝ), EqOn (⇑v) (U Q a f) (closure (Q : Set (Vec d))) ∧
        (∀ y ∉ Q, v y = 0) ∧
        Martingale (stoppedPotentialProcess Q a v ⟨⇑f, f.continuous⟩)
          ContinuousPath.canonicalFiltration μ.toMeasure

/-- Arrival in an open Euclidean ball by time T. -/
@[expose] def arrival (R : ℝ) (T : ℝ≥0) : Set (ContinuousPath (Vec d)) :=
  {w | ∃ s : ℝ≥0, s ≤ T ∧ euclideanNorm (w s) < R}

/-- The far-field hypothesis of Lemma 7.5, with the sequence limit taken first. -/
@[expose] def farField (V : ℕ → Family d) : Prop :=
  ∀ R : ℝ, 0 < R → ∀ T : ℝ≥0, 0 < T →
    Tendsto (fun x => limsup (fun n => (V n x).toMeasure (arrival R T)) atTop)
      (cocompact (Vec d)) (𝓝 0)

/-- Step 1 of Lemma 7.5. A continuous zero extension of a discounted
occupation yields the stopped martingale for deterministic-time Markov laws.
This also applies to the competing laws in Proposition 7.8. -/
@[expose] def occupationMartingaleStmt : Prop :=
  ∀ (d : ℕ), 2 ≤ d → ∀ L : Family d, markovFamily L →
    ∀ Q : Opens (Vec d), (∃ (z : Vec d) (r : ℝ), 0 < r ∧ (Q : Set (Vec d)) = openCube z r) →
    ∀ a : ℝ, 0 < a → ∀ f : 𝓓(Q, ℝ), ∀ v : C(Vec d, ℝ),
      (∀ y ∉ Q, v y = 0) → EqOn (⇑v) (occupation L Q a f) (Q : Set (Vec d)) →
      ∀ x : Vec d, Martingale (stoppedPotentialProcess Q a v ⟨⇑f, f.continuous⟩)
        ContinuousPath.canonicalFiltration (L x).toMeasure

/-- The identification in Steps 1–2 and the recovery of the occupation
functions in Step 4 of Lemma 7.5, for any weak subsequential limit. -/
@[expose] def stoppedLimitStmt : Prop :=
  ∀ (d : ℕ), 2 ≤ d → ∀ S V (U : Potentials d), selectionData S V U →
    ∀ (n : ℕ → ℕ), StrictMono n → ∀ (y : ℕ → Vec d) (x : Vec d),
    Tendsto y atTop (𝓝 x) → ∀ μ : PathLaw d,
    Tendsto (fun k => V (n k) (y k)) atTop (𝓝 μ) →
      solvesTests U x μ ∧ ∀ Q ∈ S, ∀ a : ℝ, 0 < a → ∀ f : 𝓓(Q, ℝ),
        x ∈ closure (Q : Set (Vec d)) →
        U Q a f x = ∫ w, occupationIntegral (Q : Set (Vec d)) a (⇑f) w ∂μ.toMeasure

/-- Step 3 of Lemma 7.5. The two candidate laws need not be Markov. -/
@[expose] def stoppedUniquenessStmt : Prop :=
  ∀ (d : ℕ), 2 ≤ d → ∀ (U : Potentials d) (x : Vec d) (μ ρ : PathLaw d),
    solvesTests U x μ → solvesTests U x ρ → μ = ρ

/-- Lemma 7.5. Selection on any collection containing the centered cubes,
with moving starts, uniqueness, occupation recovery and the Feller criterion. -/
@[expose] def selectionStmt : Prop :=
  ∀ (d : ℕ), 2 ≤ d → ∀ S V (U : Potentials d), selectionData S V U →
  ∃ (L : Family d) (K : SubMarkovKernelSemigroup (Vec d)), IsStrongMarkovPathFamily L K ∧
    (∀ (y : ℕ → Vec d) (x : Vec d), Tendsto y atTop (𝓝 x) →
      Tendsto (fun n => V n (y n)) atTop (𝓝 (L x))) ∧ Continuous L ∧
    (letI : MetricSpace (ContinuousPath (Vec d)) := TopologicalSpace.metrizableSpaceMetric _
     ∀ B : Set (Vec d), IsCompact B → ∀ ε : ℝ, 0 < ε →
       ∀ᶠ n in atTop, ∀ x ∈ B, levyProkhorovDist (V n x).toMeasure (L x).toMeasure < ε) ∧
    (∀ x, solvesTests U x (L x) ∧ ∀ μ, solvesTests U x μ → μ = L x) ∧
    (∀ Q ∈ S, ∀ a : ℝ, 0 < a → ∀ f : 𝓓(Q, ℝ),
      EqOn (U Q a f) (occupation L Q a f) (closure (Q : Set (Vec d)))) ∧
    (farField V → K.IsFellerKernelSemigroup)

/-- Lemma 7.6. Integer-discount adjointness on smooth centered tests implies
duality at every time and preservation of Lebesgue measure. -/
@[expose] def dualityStmt : Prop :=
  ∀ (d : ℕ), 2 ≤ d → ∀ L R : Family d, markovFamily L → markovFamily R →
    (∀ M n : ℕ+, ∀ f g : 𝓓(triadicCube d M, ℝ),
      let Q := triadicCube d M
      (∫ x in (Q : Set (Vec d)), g x * occupation L Q n.val f x) =
        ∫ x in (Q : Set (Vec d)), f x * occupation R Q n.val g x) →
    ∀ (t : ℝ≥0) (f g : Vec d →ᵇ ℝ), HasCompactSupport f → HasCompactSupport g →
      let P := fun x => ∫ w, f (w t) ∂(L x).toMeasure
      let T := fun x => ∫ w, g (w t) ∂(R x).toMeasure
      Integrable P ∧ Integrable T ∧
      (∫ x, g x * P x) = (∫ x, f x * T x) ∧ (∫ x, P x) = ∫ x, f x

end

end SpontaneousStochasticity.PathResults
