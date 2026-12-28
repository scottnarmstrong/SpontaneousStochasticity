module

public import SpontaneousStochasticity.PathResults.Interfaces.Laws
public import SpontaneousStochasticity.PathResults.Interfaces.Scales
public import SpontaneousStochasticity.Classical.Tightness
public import SpontaneousStochasticity.Interfaces.Event
public import SpontaneousStochasticity.Statements.Defs.IsInviscidLimitFamily
public import Mathlib.MeasureTheory.Measure.FiniteMeasurePi

/-! # The common exit grid, the invariant full event and independent particles -/

public section

namespace SpontaneousStochasticity.PathResults

open Algsuperdiff.StochasticProcess.Common.Regularity.Campanato (triadicLattice)
open Filter Homogenization MarkovProcess MeasureTheory ProbabilityTheory Set TopologicalSpace Viscous
open Interfaces.Gridselect Interfaces.Event Interfaces.Tight
open scoped ENNReal NNReal Topology

noncomputable section

variable {d : ℕ} {γ cstar : ℝ} {P : ProbabilityMeasure (ShellSequence d)}

abbrev ExitEvents (d : ℕ) := ℤ → ℤ → Vec d → Set (ShellSequence d)

/-- The selection event of Lemma 7.13 uses precisely the two scales at
each positive level and centers inside the cube three levels larger. -/
@[expose] def gridEvent (B : Set (ShellSequence d)) (A : ExitEvents d) (k : ℕ → ℕ) :=
  B ∩ {j | ∀ᶠ N : ℕ in atTop, ∀ m ∈ ({(N : ℤ), -(N : ℤ)} : Set ℤ),
    ∀ z ∈ limitExitGrid d m 3, j ∈ A m (m - k N) z}

/-- The time mesh of Lemma 7.13. -/
@[expose] def gridTime (γ c : ℝ) (N k : ℕ) : ℝ :=
  c * (3 : ℝ)^k / (4 * tightnessDiscount γ (-(N : ℤ) - k))

/-- The two conclusions on each regular sample in the selection event. -/
@[expose] def gridBounds (hd : 2 ≤ d) (hg : 0 < γ ∧ γ ≤ 1/32)
    (c : ℝ) (k : ℕ → ℕ) (j : OmegaReg d γ) : Prop :=
  ∀ neg : Bool,
    let V := livePathLawFor hd hg (if neg then Gauge.negateOmegaReg j else j)
    (∀ K : Set (Vec d), IsCompact K → ∀ T : ℝ≥0, 0 < T →
      ∀ᶠ N : ℕ in atTop,
        let δ := gridTime γ c N (k N)
        ∃ b : ℝ, 0 < b ∧ ∀ ν : Ioi (0 : ℝ), ν.1 ≤ b → ∀ x ∈ K,
          (V ν x).toMeasure {w | Real.sqrt d * (3 : ℝ) ^ (-(N : ℤ)) <
            SpontaneousStochasticity.Classical.pathModulus w T δ.toNNReal} ≤
            ENNReal.ofReal ((2 + (T : ℝ) / δ) * Real.exp (-4 * d * (N : ℝ)))) ∧
    ∀ R : ℝ, 0 < R → ∀ T : ℝ≥0, 0 < T →
      Tendsto (fun x => limsup (fun ν => (V ν x).toMeasure (arrival R T))
        (comap Subtype.val (𝓝[>] (0 : ℝ)))) (cocompact (Vec d)) (𝓝 0)

/-- The grid witnesses include the actual events of Lemma 7.12 and the
closed-cube event. The bounds hold throughout their specified intersection. -/
@[expose] def selectionGrid (hd : 2 ≤ d) (hg : 0 < γ ∧ γ ≤ 1/32)
    (P : ProbabilityMeasure (ShellSequence d)) (c : ℝ) (k : ℕ → ℕ)
    (B : Set (ShellSequence d)) (A : ExitEvents d) : Prop :=
  letI : NeZero d := ⟨by omega⟩
  Interfaces.Closed.isClosedCubeEvent hd hg P B ∧
    (∀ m n : ℤ, (d : ℤ) + 3 ≤ m - n →
      ∀ z ∈ triadicLattice (d := d) ((3 : ℝ) ^ (m-2)),
        A m n z ⊆ B ∧ isSmallViscosityExitEvent hd hg P c m n z (A m n z)) ∧
    MeasurableSet (gridEvent B A k) ∧ P.toMeasure (gridEvent B A k) = 1 ∧
    ∀ j : OmegaReg d γ, j.1 ∈ gridEvent B A k → gridBounds hd hg c k j

/-- Lemma 7.13. A single grid gives the explicit modulus bound and vanishing
arrival probability from distant starts, for both signs. -/
@[expose] def exitGridStmt : Prop :=
  ∀ (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ), 0 < cstar →
    ∃ g : Ioc (0 : ℝ) (1/32), ∀ (γ : ℝ) (hγ : 0 < γ ∧ γ ≤ g.1),
      ∃ (c : ℝ) (k : ℕ → ℕ), c ∈ Ioc (0 : ℝ) 1 ∧
        (∀ N : ℕ, 1 ≤ N → isLimitGridGap d c N (k N)) ∧
        ∀ P : ProbabilityMeasure (ShellSequence d), ShellLaw d γ cstar P →
          ∃ B A, selectionGrid hd ⟨hγ.1, hγ.2.trans g.2.2⟩ P c k B A

/-- The path laws on the event in Proposition 8.1 are those of Theorem 1.1.
The formulation with moving starts is used in Corollary 8.3. -/
@[expose] def selectedLaws (V : Ioi (0 : ℝ) → Family d) (L : Family d) : Prop :=
  Continuous L ∧
    (∀ x, Tendsto (fun p : Ioi (0 : ℝ) × Vec d => V p.1 p.2)
      (comap Subtype.val (𝓝[>] (0 : ℝ)) ×ˢ 𝓝 x) (𝓝 (L x))) ∧
    (∃ K : SubMarkovKernelSemigroup (Vec d), IsStrongMarkovPathFamily L K ∧
      K.IsFellerKernelSemigroup) ∧
    ∀ x y, (L x).toMeasure {w | ∃ t : ℝ≥0, 0 < t ∧ w t = y} = 0

/-- One invariant event carrying the selection, the literal thresholds of
Proposition 3.10 and the indicated property of the selected laws. -/
@[expose] def commonWith
    (extra : ∀ d : ℕ, (Ioi (0 : ℝ) → Family d) → Family d → Prop) : Prop :=
  ∀ (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ), 0 < cstar →
    ∃ (g : Ioc (0 : ℝ) (1/32)) (p : ExitParameters) (b C a : ℝ), 0 < b ∧ 0 < C ∧ 0 < a ∧
    ∀ (γ : ℝ) (hγ : 0 < γ ∧ γ ≤ g.1),
      let hg : 0 < γ ∧ γ ≤ 1/32 := ⟨hγ.1, hγ.2.trans g.2.2⟩
      ∃ (c : ℝ) (k : ℕ → ℕ), c ∈ Ioc (0 : ℝ) 1 ∧
      (∀ N : ℕ, 1 ≤ N → isLimitGridGap d c N (k N)) ∧
      ∀ (P : ProbabilityMeasure (ShellSequence d)) (hP : ShellLaw d γ cstar P),
        let S := fun (m : ℤ) (i : ℕ+) => threshold hP p (Cellprob.cellDyadicViscosity i.val) m 0
        exitEstimates hd hg hP p b C ∧
        ∃ B A, selectionGrid hd hg P c k B A ∧
          ∃ (E : Set (ShellSequence d)) (hE : E ⊆ OmegaReg d γ) (L : E → Family d),
            isFinalSelectionEvent γ a P S E ∧ E ⊆ gridEvent B A k ∧
            (∀ j ∈ E, ∀ m i, S m i j < ⊤) ∧
            IsInviscidLimitFamily P (livePathLawFor hd hg) E hE L ∧
            ∀ j : E, let V := livePathLawFor hd hg ⟨j.1, hE j.2⟩
                     selectedLaws V (L j) ∧ extra d V (L j)

/-- Proposition 8.1. All dyadic thresholds are finite and their lower limits
obey one logarithmic envelope on a sign and dilation invariant full event. -/
@[expose] def commonEventStmt : Prop := commonWith (fun _ _ _ => True)

/-- The assertion of Corollary 8.3 for one sample, for every metric inducing
the product topology. Product measures are formed before the choice of metric. -/
@[expose] def particles (d : ℕ) (V : Ioi (0 : ℝ) → Family d) (L : Family d) : Prop :=
  (∀ n : ℕ,
    let State := Fin n → Vec d
    let Paths := Fin n → ContinuousPath (Vec d)
    let τ : TopologicalSpace Paths := inferInstance
    let product := fun x : State => ProbabilityMeasure.pi (fun i => L (x i))
    let productNu := fun (nu : {v : ℝ // 0 < v}) (x : State) =>
      ProbabilityMeasure.pi (fun i => V nu (x i))
    (∀ ρ : MetricSpace Paths, ρ.toUniformSpace.toTopologicalSpace = τ →
      letI : MetricSpace Paths := ρ
      ∀ K : Set State, IsCompact K →
      ∀ eps : ℝ, 0 < eps → ∃ delta : ℝ, 0 < delta ∧
        ∀ nu : {v : ℝ // 0 < v}, nu.1 < delta → ∀ x ∈ K,
          levyProkhorovDist (productNu nu x).toMeasure (product x).toMeasure < eps) ∧
    (let law := fun x : State =>
        Measure.map (ContinuousMap.pi (A := ℝ≥0) (X := fun _ : Fin n => Vec d))
          (product x).toMeasure
      ∃ K : SubMarkovKernelSemigroup State,
        K.IsFellerKernelSemigroup ∧ Measurable law ∧ K.IsConservative ∧
        (∀ x, law x {w : ContinuousPath State | w 0 = x} = 1) ∧
        (∀ (t : ℝ≥0) x, (law x).map (ContinuousPath.eval t) = K t x) ∧
        ∀ (x : State) (tau : ContinuousPath State → WithTop ℝ≥0)
          (htau : IsStoppingTime (ContinuousPath.canonicalFiltration (alpha := State)) tau)
          (B : Set (ContinuousPath State)), MeasurableSet[htau.measurableSpace] B →
            let past := (law x).restrict (B ∩ {w | tau w < ⊤})
            past.map (fun w => ContinuousPath.shift ((tau w).untopD 0) w) =
              past.bind (fun w => law (w ((tau w).untopD 0)))) ∧
    (∀ (x : State) (k : ℕ) (retain : Fin k ↪ Fin n),
      (product x).toMeasure.map (fun w i => w (retain i)) =
        (ProbabilityMeasure.pi (fun i => L (x (retain i)))).toMeasure)) ∧
  ∀ x y : Vec d,
    ∀ᵐ w : ContinuousPath (Vec d) × ContinuousPath (Vec d)
      ∂((L x).toMeasure.prod (L y).toMeasure),
      (∀ t : ℚ, 0 < t →
        w.1 (Real.toNNReal (t : ℝ)) ≠ w.2 (Real.toNNReal (t : ℝ))) ∧
      ∀ T : ℝ≥0, 0 < T → ∃ t : ℝ≥0, t ≤ T ∧ w.1 t ≠ w.2 t

/-- Corollary 8.3. The same common event carries convergence and the process
properties for all finite products, and rational-time separation. -/
@[expose] def independentParticlesStmt : Prop := commonWith particles

end

end SpontaneousStochasticity.PathResults
