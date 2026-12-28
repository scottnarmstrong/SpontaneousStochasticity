module

public import SpontaneousStochasticity.Interfaces.Markov
public import SpontaneousStochasticity.CutoffRegularity.LiteralDepth
public import SpontaneousStochasticity.Statements.Defs.IsInviscidLimitFamily
public import SpontaneousStochasticity.Holdercut.Finite
public import SpontaneousStochasticity.Cellprob.Factors
public import SpontaneousStochasticity.Goodexit.SignedDepth
public import SpontaneousStochasticity.Threshold.Tails
public import Algsuperdiff.Section5.Support.AuxiliaryScale
public import SpontaneousStochasticity.Scale.Path
public import Mathlib.Order.LiminfLimsup

/-! # Interfaces for the common limit event and covariance on that event -/

public section

namespace SpontaneousStochasticity.Interfaces.Event

open Algsuperdiff.StochasticProcess.Common.Regularity.Campanato (triadicLattice)
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3.Cutoff Algsuperdiff.Section4.Support Algsuperdiff.Section5.Support
open Filter Homogenization MarkovProcess MeasureTheory Set
open Gridselect Lpselect Markov Tight
open scoped ENNReal NNReal

noncomputable section

/-- The full event where the Hölder estimate holds at the prescribed depth, for both signs
and all allowed cutoffs, data and traces. -/
@[expose] def isOccupationHolderEvent {d : ℕ} {gamma cstar : ℝ}
    (hg : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32)
    (P : ProbabilityMeasure (ShellSequence d)) (hP : ShellLaw d gamma cstar P)
    (Creg C₁ : ℝ) (kC : ℕ) (M l : ℕ+) (E : Set (ShellSequence d)) : Prop :=
  let alpha := 1 - Creg * Real.sqrt gamma
  let nu := Cellprob.cellDyadicViscosity l.val
  let m : ℤ := M.val
  let Q := openCube (0 : Vec d) ((3 : ℝ) ^ m)
  let s := (effectiveDiffusivity P hP m nu).1
  let X := CutoffRegularity.literalCutoffDepth hP nu C₁ alpha kC m 0
  MeasurableSet E ∧ P.toMeasure E = 1 ∧
  ∃ hreg : E ⊆ OmegaReg d gamma, ∀ j : E, ∀ (neg : Bool) (L : Option ℤ), (∀ n ∈ L, m ≤ n) →
    let sign : ℝ := if neg then -1 else 1
    let sample : OmegaReg d gamma := ⟨j.1, hreg j.2⟩
    let b := fun (n : ℤ) x => sign • cutoff n (Gauge.cutoffSampleOfOmegaReg hg.1 sample) x
    let bInf := fun x => sign • anchoredStream hg sample x
    ∀ g : Vec d → Vec d, Holdercut.holdercutDataSeminorm Q g < ⊤ →
      ∀ u : H1Function Q,
        IsDivFormWeakSolutionOn (fun x => (nu : ℝ) • (1 : Mat d) + (L.elim bInf b) x) Q u g →
        ∀ V : Set (Vec d), (V = openCube 0 ((3 : ℝ) ^ (m - 1)) ∨
            (V = closure (Q : Set (Vec d)) ∧ ∃ w : H10Function Q, u = w.toH1Function)) →
          ∃ v : Vec d → ℝ, (v =ᵐ[volume.restrict (V ∩ Q)] u.toFun) ∧ ContinuousOn v V ∧
            (V = closure (Q : Set (Vec d)) → ∀ x ∈ closure (Q : Set (Vec d)) \ Q, v x = 0) ∧
            ∀ x ∈ V, ∀ z ∈ V,
              (3 : ℝ) ^ (alpha * (m : ℝ)) * |v x - v z| ≤
                Creg * (3 : ℝ) ^ ((1 - alpha) * (X j.1 : ℝ) / 2) *
                  Holdercut.holdercutEstimateDatum m 0 s u.toFun g * euclideanDist x z ^ alpha

/-- The probability-one Hölder events. -/
@[expose] def occupationHolderEventExistsStmt : Prop :=
  ∀ (d : ℕ), 2 ≤ d → ∀ cstar : ℝ, 0 < cstar →
    ∃ (kC : ℕ) (C₁ Creg : ℝ) (g₀ : {r : ℝ // 0 < r ∧ r ≤ (1 : ℝ) / 32}),
      1 ≤ Creg ∧ Creg * Real.sqrt g₀.1 ≤ 1 / 4 ∧
      ∀ (gamma : ℝ) (hg : 0 < gamma ∧ gamma ≤ g₀.1)
        (P : ProbabilityMeasure (ShellSequence d)) (hP : ShellLaw d gamma cstar P)
        (M l : ℕ+),
        ∃ E, isOccupationHolderEvent ⟨hg.1, hg.2.trans g₀.2.2⟩ P hP Creg C₁ kC M l E

/-- The lower limit of the prescribed depths. -/
@[expose] def occupationDepthLiminf {d : ℕ} (X : ℕ+ → ℕ+ → ShellSequence d → ℕ)
    (M : ℕ+) (j : ShellSequence d) : ℕ∞ :=
  liminf (fun l : ℕ+ => (X M l j : ℕ∞)) atTop

/-- The occupation event. -/
@[expose] def omegaOcc {d : ℕ} (gamma : ℝ) (sel : Set (ShellSequence d))
    (X : ℕ+ → ℕ+ → ShellSequence d → ℕ)
    (E : ℕ+ → ℕ+ → Set (ShellSequence d)) : Set (ShellSequence d) :=
  sel ∩ selectionSymmetryHull gamma
    (⋂ M : ℕ+, {j | occupationDepthLiminf X M j < ⊤} ∩ ⋂ l : ℕ+, E M l)

/-- Simultaneous bounded dyadic depths. -/
@[expose] def occupationModulusOccEventStmt : Prop :=
  ∀ {d : ℕ} (cstar Creg C₁ : ℝ) (kC : ℕ), 0 < Creg →
    ∀ (gamma : ℝ) (hg : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32),
    Creg * Real.sqrt gamma ≤ 1 / 4 →
    ∀ (P : ProbabilityMeasure (ShellSequence d)) (hP : ShellLaw d gamma cstar P),
    ∀ (cc tight ex : Set (ShellSequence d)),
      let sel := omegaSel gamma cc tight ex
      MeasurableSet sel → P.toMeasure sel = 1 →
      let alpha := 1 - Creg * Real.sqrt gamma
      let X := fun (M l : ℕ+) =>
        CutoffRegularity.literalCutoffDepth hP (Cellprob.cellDyadicViscosity l.val)
          C₁ alpha kC (M.val : ℤ) 0
      (∀ M l : ℕ+, Measurable (X M l)) →
      (∀ (M l : ℕ+) (k : ℕ),
        P.toMeasure {j | k ≤ X M l j} ≤
          ENNReal.ofReal (Creg * Real.exp
            (-((1 - alpha) ^ 2 * ((k : ℝ) - Creg)) / (Creg * gamma)))) →
      ∀ E : ℕ+ → ℕ+ → Set (ShellSequence d),
        (∀ M l, isOccupationHolderEvent hg P hP Creg C₁ kC M l (E M l)) →
        let occ := omegaOcc gamma sel X E
        MeasurableSet occ ∧ P.toMeasure occ = 1 ∧ occ ⊆ sel ∧
        SignInvariant occ ∧ (∀ m : ℤ, Shell.dilate gamma m ⁻¹' occ = occ) ∧
        ∀ j ∈ occ, ∀ M : ℕ+, occupationDepthLiminf X M j < ⊤ ∧ ∀ l : ℕ+, j ∈ E M l

/-- The full event `D_{m,l}`, with its threshold and exit bound. -/
@[expose] def isCenteredExitEvent {d : ℕ} (hd : 2 ≤ d) {gamma : ℝ}
    (hg : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32) (cstar c : ℝ)
    (P : ProbabilityMeasure (ShellSequence d)) (m : ℤ) (l : ℕ+)
    (S : ShellSequence d → ℝ≥0∞) (D : Set (ShellSequence d)) : Prop :=
  let nu := Cellprob.cellDyadicViscosity l.val
  MeasurableSet D ∧ P.toMeasure D = 1 ∧
  ∃ hreg : D ⊆ OmegaReg d gamma, ∀ j : D, ∀ neg : Bool,
    let sample : OmegaReg d gamma := ⟨j.1, hreg j.2⟩
    let signed := if neg then Gauge.negateOmegaReg sample else sample
    ∀ (t : ℝ≥0), 0 < t →
      let b := displacementMinScale nu.1 cstar gamma (t : ℝ) m
      S j.1 ≤ ENNReal.ofReal b →
      ∀ x ∈ openCube (0 : Vec d) ((3 : ℝ) ^ (m - 1)),
        (Viscous.livePathLawFor hd hg signed nu x).toMeasure
          {w | ContinuousPath.exitTime (openCube (0 : Vec d) ((3 : ℝ) ^ m)) w ≤ (t : ℝ≥0∞)} ≤
            ENNReal.ofReal (Real.exp (-c * b))

/-- The centered dyadic specialization `S_{m,2^{-l}}(0)`. -/
@[expose] def centeredDyadicExitThreshold {d : ℕ} {gamma cstar : ℝ}
    (P : ProbabilityMeasure (ShellSequence d)) (hP : ShellLaw d gamma cstar P)
    (delta Creg C₀ ep : ℝ) (m : ℤ) (l : ℕ+) (j : ShellSequence d) : ℝ≥0∞ :=
  let nu := Cellprob.cellDyadicViscosity l.val
  Threshold.exitThreshold delta gamma
    (Goodexit.centeredExitDepth (CoarseObservables.cutoffABKModel P hP nu) Creg C₀ ep m j)

/-- Existence of the probability-one centered exit events. -/
@[expose] def centeredExitEventExistsStmt : Prop :=
  ∀ (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ), 0 < cstar →
    ∃ (c C delta Creg C₀ ep : ℝ) (g₀ : {r : ℝ // 0 < r ∧ r ≤ (1 : ℝ) / 32}),
      0 < c ∧ 0 < C ∧ delta ∈ Ioc (0 : ℝ) (1 / 4) ∧
      ∀ (gamma : ℝ) (hg : 0 < gamma ∧ gamma ≤ g₀.1)
        (P : ProbabilityMeasure (ShellSequence d)) (hP : ShellLaw d gamma cstar P)
        (m : ℤ) (l : ℕ+),
        let S := centeredDyadicExitThreshold P hP delta Creg C₀ ep m l
        Measurable S ∧
        (∀ u : ℝ, 0 ≤ u →
          P.toMeasure {j | ENNReal.ofReal u < S j} ≤ ENNReal.ofReal (C * Real.exp (-c * u))) ∧
        ∃ D, isCenteredExitEvent hd ⟨hg.1, hg.2.trans g₀.2.2⟩ cstar c P m l S D

/-- The dyadic lower limit of the thresholds. -/
@[expose] def limitThresholdLiminf {d : ℕ} (S : ℤ → ℕ+ → ShellSequence d → ℝ≥0∞)
    (m : ℤ) (j : ShellSequence d) : ℝ≥0∞ :=
  liminf (fun l : ℕ+ => S m l j) atTop

/-- The logarithmic threshold condition. -/
@[expose] def limitThresholdLogBound {d : ℕ} (a : ℝ)
    (S : ℤ → ℕ+ → ShellSequence d → ℝ≥0∞) (j : ShellSequence d) : Prop :=
  ∃ n : ℕ+, ∀ m : ℤ, n.val ≤ m.natAbs →
    limitThresholdLiminf S m j ≤ ENNReal.ofReal (a * Real.log (2 + m.natAbs))

/-- The final common event, defined as a hull. -/
@[expose] def omegaStar {d : ℕ} (gamma a : ℝ) (occ : Set (ShellSequence d))
    (S : ℤ → ℕ+ → ShellSequence d → ℝ≥0∞)
    (D : ℤ → ℕ+ → Set (ShellSequence d)) : Set (ShellSequence d) :=
  selectionSymmetryHull gamma (occ ∩ {j | limitThresholdLogBound a S j} ∩ ⋂ m : ℤ, ⋂ l : ℕ+, D m l)

/-- A common event for selection and exits. -/
@[expose] def limitEventStmt : Prop :=
  ∀ (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ), 0 < cstar →
    ∀ (c C : ℝ), 0 < c → 0 < C →
    ∃ a : ℝ, 0 < a ∧
    ∀ (gamma : ℝ) (hg : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32)
      (P : ProbabilityMeasure (ShellSequence d)) (hP : ShellLaw d gamma cstar P),
    ∀ (occ : Set (ShellSequence d)), MeasurableSet occ → P.toMeasure occ = 1 →
    ∀ delta Creg C₀ ep : ℝ,
      let S := centeredDyadicExitThreshold P hP delta Creg C₀ ep
      (∀ m l, Measurable (S m l)) →
      (∀ (m : ℤ) (l : ℕ+) (u : ℝ), 0 ≤ u →
        P.toMeasure {j | ENNReal.ofReal u < S m l j} ≤ ENNReal.ofReal (C * Real.exp (-c * u))) →
      ∀ D : ℤ → ℕ+ → Set (ShellSequence d),
        (∀ m l, isCenteredExitEvent hd hg cstar c P m l (S m l) (D m l)) →
        let star := omegaStar gamma a occ S D
        MeasurableSet star ∧ P.toMeasure star = 1 ∧ SignInvariant star ∧
        (∀ m : ℤ, Shell.dilate gamma m ⁻¹' star = star) ∧
        star ⊆ occ ∩ (⋂ m : ℤ, ⋂ l : ℕ+, D m l) ∧ ∀ j ∈ star, limitThresholdLogBound a S j

/-- The event witness for the final selection. -/
@[expose] def isFinalSelectionEvent {d : ℕ} (gamma a : ℝ)
    (P : ProbabilityMeasure (ShellSequence d)) (S : ℤ → ℕ+ → ShellSequence d → ℝ≥0∞)
    (A : Set (ShellSequence d)) : Prop :=
  MeasurableSet A ∧ P.toMeasure A = 1 ∧ SignInvariant A ∧
    (∀ m : ℤ, Shell.dilate gamma m ⁻¹' A = A) ∧ A ⊆ OmegaReg d gamma ∧
    ∀ j ∈ A, limitThresholdLogBound a S j

/-- The common event and logarithmic bound. -/
@[expose] def selectionEventStmt : Prop :=
  ∀ (d : ℕ), 2 ≤ d → ∀ cstar : ℝ, 0 < cstar →
    ∀ (c C : ℝ), 0 < c → 0 < C →
    ∃ a : ℝ, 0 < a ∧
      ∀ (gamma : ℝ), (0 < gamma ∧ gamma ≤ (1 : ℝ) / 32) →
      ∀ (P : ProbabilityMeasure (ShellSequence d)) (hP : ShellLaw d gamma cstar P),
      ∀ delta Creg C₀ ep : ℝ,
        let S := centeredDyadicExitThreshold P hP delta Creg C₀ ep
        (∀ m l, Measurable (S m l)) →
        (∀ (m : ℤ) (l : ℕ+) (u : ℝ), 0 ≤ u →
          P.toMeasure {j | ENNReal.ofReal u < S m l j} ≤ ENNReal.ofReal (C * Real.exp (-c * u))) →
        ∃ A, isFinalSelectionEvent gamma a P S A

/-- The fixed-start characterization at every sample of an event. -/
@[expose] def selectedOnEvent {d : ℕ} (hd : 2 ≤ d) {gamma : ℝ}
    (hg : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32) {A : Set (ShellSequence d)}
    (hreg : A ⊆ OmegaReg d gamma) (L : A → Vec d → PathLaw d) : Prop :=
  ∀ j : A, isSelectedPathLaw hd hg ⟨j.1, hreg j.2⟩ (L j)

/-- The final event is invariant under dilation. -/
@[expose] def limitCovarianceAStmt : Prop :=
  ∀ {d : ℕ} (gamma a : ℝ) (occ : Set (ShellSequence d))
    (S : ℤ → ℕ+ → ShellSequence d → ℝ≥0∞) (D : ℤ → ℕ+ → Set (ShellSequence d)),
    let star := omegaStar gamma a occ S D
    ∀ m : ℤ, Shell.dilate gamma m ⁻¹' star = star

/-- Triadic covariance of the selected laws. -/
@[expose] def limitCovarianceBStmt : Prop :=
  ∀ {d : ℕ} (hd : 2 ≤ d) (gamma a : ℝ) (hg : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32)
    (occ : Set (ShellSequence d)) (S : ℤ → ℕ+ → ShellSequence d → ℝ≥0∞)
    (D : ℤ → ℕ+ → Set (ShellSequence d)),
    let star := omegaStar gamma a occ S D
    ∀ (hreg : star ⊆ OmegaReg d gamma) (L : star → Vec d → PathLaw d),
      selectedOnEvent hd hg hreg L →
        ∀ (j : star) (m : ℤ) (x : Vec d),
          ∃ hm : Shell.dilate gamma m j.1 ∈ star,
            Scale.affinePullbackLaw 0 ((3 : ℝ) ^ m)
                (Real.toNNReal ((3 : ℝ) ^ ((2 - gamma) * (m : ℝ)))) (L j x) =
              L ⟨Shell.dilate gamma m j.1, hm⟩ ((3 : ℝ) ^ (-m) • x)

/-- Translation covariance at two admissible samples. -/
@[expose] def limitCovarianceCStmt : Prop :=
  ∀ {d : ℕ} (hd : 2 ≤ d) (gamma a : ℝ) (hg : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32)
    (occ : Set (ShellSequence d)) (S : ℤ → ℕ+ → ShellSequence d → ℝ≥0∞)
    (D : ℤ → ℕ+ → Set (ShellSequence d)),
    let star := omegaStar gamma a occ S D
    ∀ (hreg : star ⊆ OmegaReg d gamma) (L : star → Vec d → PathLaw d),
      selectedOnEvent hd hg hreg L →
        ∀ (j : star) (z : Vec d) (hz : ShellField.translateSequence z j.1 ∈ star)
          (x : Vec d),
          Scale.affinePullbackLaw z 1 1 (L j (x + z)) =
            L ⟨ShellField.translateSequence z j.1, hz⟩ x

/-- Killed convergence and tightness on the final event. -/
@[expose] def selectionIStmt : Prop :=
  ∀ {d : ℕ} (hd : 2 ≤ d) {gamma : ℝ} (hg : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32)
    (P : ProbabilityMeasure (ShellSequence d))
    (cc : Set (ShellSequence d)),
    letI : NeZero d := ⟨Nat.ne_of_gt (lt_of_lt_of_le Nat.zero_lt_two hd)⟩
    Closed.isClosedCubeEvent hd hg P cc →
    ∀ (c : ℝ), 0 < c → c ≤ 1 →
    ∀ A : ℤ → ℤ → Vec d → Set (ShellSequence d),
      (∀ m n : ℤ, (d : ℤ) + 3 ≤ m - n → ∀ z ∈ triadicLattice (d := d) ((3 : ℝ) ^ (m - 2)),
        isSmallViscosityExitEvent hd hg P c m n z (A m n z)) →
    ∀ k : {m : ℤ // m ≠ 0} → ℕ, (∀ m, isLimitGridGap d c m.1 (k m)) →
    ∀ (a : ℝ) (occ : Set (ShellSequence d)),
      occ ⊆ omegaSel gamma cc (omegaTight cc A) (omegaEx k A) →
    ∀ (S : ℤ → ℕ+ → ShellSequence d → ℝ≥0∞) (D : ℤ → ℕ+ → Set (ShellSequence d)),
      let star := omegaStar gamma a occ S D
      ∀ (hreg : star ⊆ OmegaReg d gamma) (j : star) (neg : Bool),
        let sample : OmegaReg d gamma := ⟨j.1, hreg j.2⟩
        let signed := if neg then Gauge.negateOmegaReg sample else sample
        killedResolventsConverge hd hg signed ∧ viscousTightFromCompacts hd hg signed

/-- The conservative Feller family on the final event. -/
@[expose] def selectionIiStmt : Prop :=
  ∀ {d : ℕ} (hd : 2 ≤ d) {gamma : ℝ} (hg : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32)
    (P : ProbabilityMeasure (ShellSequence d))
    (cc : Set (ShellSequence d)),
    letI : NeZero d := ⟨Nat.ne_of_gt (lt_of_lt_of_le Nat.zero_lt_two hd)⟩
    Closed.isClosedCubeEvent hd hg P cc →
    ∀ (c : ℝ), 0 < c → c ≤ 1 →
    ∀ A : ℤ → ℤ → Vec d → Set (ShellSequence d),
      (∀ m n : ℤ, (d : ℤ) + 3 ≤ m - n → ∀ z ∈ triadicLattice (d := d) ((3 : ℝ) ^ (m - 2)),
        isSmallViscosityExitEvent hd hg P c m n z (A m n z)) →
    ∀ k : {m : ℤ // m ≠ 0} → ℕ, (∀ m, isLimitGridGap d c m.1 (k m)) →
    ∀ (a : ℝ) (occ : Set (ShellSequence d)),
      occ ⊆ omegaSel gamma cc (omegaTight cc A) (omegaEx k A) →
    ∀ (S : ℤ → ℕ+ → ShellSequence d → ℝ≥0∞) (D : ℤ → ℕ+ → Set (ShellSequence d)),
      let star := omegaStar gamma a occ S D
      ∀ (hreg : star ⊆ OmegaReg d gamma) (L : star → Vec d → PathLaw d),
        selectedOnEvent hd hg hreg L →
        ∀ j : star,
          (∀ x, (L j x).toMeasure {w : ContinuousPath (Vec d) | w 0 = x} = 1) ∧
          Continuous (L j) ∧ selectedCompactUniform hd hg ⟨j.1, hreg j.2⟩ (L j) ∧
          ∃ K : SubMarkovKernelSemigroup (Vec d),
            IsStrongMarkovPathFamily (L j) K ∧ K.IsFellerKernelSemigroup

/-- The uniform statement of the main theorem, with a compatible path-space
metric. -/
@[expose] def mainUniformLPStmt : Prop :=
  ∀ {d : ℕ} (hd : 2 ≤ d) {gamma : ℝ} (hg : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32)
    (P : ProbabilityMeasure (ShellSequence d))
    (cc : Set (ShellSequence d)),
    letI : NeZero d := ⟨Nat.ne_of_gt (lt_of_lt_of_le Nat.zero_lt_two hd)⟩
    Closed.isClosedCubeEvent hd hg P cc →
    ∀ (c : ℝ), 0 < c → c ≤ 1 →
    ∀ A : ℤ → ℤ → Vec d → Set (ShellSequence d),
      (∀ m n : ℤ, (d : ℤ) + 3 ≤ m - n → ∀ z ∈ triadicLattice (d := d) ((3 : ℝ) ^ (m - 2)),
        isSmallViscosityExitEvent hd hg P c m n z (A m n z)) →
    ∀ k : {m : ℤ // m ≠ 0} → ℕ, (∀ m, isLimitGridGap d c m.1 (k m)) →
    ∀ (a : ℝ) (occ : Set (ShellSequence d)),
      occ ⊆ omegaSel gamma cc (omegaTight cc A) (omegaEx k A) →
    ∀ (S : ℤ → ℕ+ → ShellSequence d → ℝ≥0∞) (D : ℤ → ℕ+ → Set (ShellSequence d)),
      let star := omegaStar gamma a occ S D
      ∀ (hreg : star ⊆ OmegaReg d gamma) (L : star → Vec d → PathLaw d),
        selectedOnEvent hd hg hreg L →
        ∀ j : star, selectedCompactUniform hd hg ⟨j.1, hreg j.2⟩ (L j)

/-- Reversal and Lebesgue invariance. -/
@[expose] def introDualityLebesgueStmt : Prop :=
  ∀ {d : ℕ} (hd : 2 ≤ d) {gamma : ℝ} (hg : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32)
    (P : ProbabilityMeasure (ShellSequence d))
    (cc : Set (ShellSequence d)),
    letI : NeZero d := ⟨Nat.ne_of_gt (lt_of_lt_of_le Nat.zero_lt_two hd)⟩
    Closed.isClosedCubeEvent hd hg P cc →
    ∀ (c : ℝ), 0 < c → c ≤ 1 →
    ∀ A : ℤ → ℤ → Vec d → Set (ShellSequence d),
      (∀ m n : ℤ, (d : ℤ) + 3 ≤ m - n → ∀ z ∈ triadicLattice (d := d) ((3 : ℝ) ^ (m - 2)),
        isSmallViscosityExitEvent hd hg P c m n z (A m n z)) →
    ∀ k : {m : ℤ // m ≠ 0} → ℕ, (∀ m, isLimitGridGap d c m.1 (k m)) →
    ∀ (a : ℝ) (occ : Set (ShellSequence d)),
      occ ⊆ omegaSel gamma cc (omegaTight cc A) (omegaEx k A) →
    ∀ (S : ℤ → ℕ+ → ShellSequence d → ℝ≥0∞) (D : ℤ → ℕ+ → Set (ShellSequence d)),
      let star := omegaStar gamma a occ S D
      ∀ (hreg : star ⊆ OmegaReg d gamma) (hsign : SignInvariant star)
        (L : star → Vec d → PathLaw d),
        selectedOnEvent hd hg hreg L →
        ∀ j : star,
          selectedLebesgueDuality (L j) (L ⟨ShellField.negateSequence j.1, (hsign j.1).2 j.2⟩)

/-- Joint weak-Borel measurability on the final event. -/
@[expose] def selectionMeasurableStmt : Prop :=
  ∀ {d : ℕ} (hd : 2 ≤ d) (gamma a : ℝ) (hg : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32)
    (occ : Set (ShellSequence d)) (S : ℤ → ℕ+ → ShellSequence d → ℝ≥0∞)
    (D : ℤ → ℕ+ → Set (ShellSequence d)),
    let star := omegaStar gamma a occ S D
    ∀ (hreg : star ⊆ OmegaReg d gamma) (neg : Bool) (L : star → Vec d → PathLaw d),
      (∀ j : star,
        let sample : OmegaReg d gamma := ⟨j.1, hreg j.2⟩
        isSelectedPathLaw hd hg (if neg then Gauge.negateOmegaReg sample else sample) (L j)) →
      @Measurable _ _ inferInstance (borel (PathLaw d)) (Function.uncurry L)

/-- Selection with all clauses on one event. -/
@[expose] def selectionPropStmt : Prop :=
  selectionConditionalStmt ∧
  ∀ (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ), 0 < cstar →
    ∀ (c C : ℝ), 0 < c → 0 < C →
    ∃ (a : ℝ) (g₀ : {r : ℝ // 0 < r ∧ r ≤ (1 : ℝ) / 32}), 0 < a ∧
    ∀ (gamma : ℝ) (hg : 0 < gamma ∧ gamma ≤ g₀.1)
      (P : ProbabilityMeasure (ShellSequence d)) (hP : ShellLaw d gamma cstar P),
    ∀ delta Creg C₀ ep : ℝ,
      let S := centeredDyadicExitThreshold P hP delta Creg C₀ ep
      (∀ m l, Measurable (S m l)) →
      (∀ (m : ℤ) (l : ℕ+) (u : ℝ), 0 ≤ u →
        P.toMeasure {j | ENNReal.ofReal u < S m l j} ≤ ENNReal.ofReal (C * Real.exp (-c * u))) →
      let hsmall : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32 := ⟨hg.1, hg.2.trans g₀.2.2⟩
      ∃ (A : Set (ShellSequence d)) (hreg : A ⊆ OmegaReg d gamma)
        (hsign : SignInvariant A) (L : A → Vec d → PathLaw d),
        isFinalSelectionEvent gamma a P S A ∧ selectedOnEvent hd hsmall hreg L ∧
        (∀ j : A,
          killedResolventsConverge hd hsmall ⟨j.1, hreg j.2⟩ ∧
            viscousTightFromCompacts hd hsmall ⟨j.1, hreg j.2⟩) ∧
        ((∀ j : A,
            (∀ x, (L j x).toMeasure {w : ContinuousPath (Vec d) | w 0 = x} = 1) ∧ Continuous (L j)) ∧
          IsInviscidLimitFamily P (Viscous.livePathLawFor hd hsmall) A hreg L ∧
          ∀ j : A, ∃ K : SubMarkovKernelSemigroup (Vec d),
            IsStrongMarkovPathFamily (L j) K ∧ K.IsFellerKernelSemigroup) ∧
        (∀ j : A,
          selectedLebesgueDuality (L j) (L ⟨ShellField.negateSequence j.1, (hsign j.1).2 j.2⟩)) ∧
        @Measurable _ _ inferInstance (borel (PathLaw d)) (Function.uncurry L)

end

end SpontaneousStochasticity.Interfaces.Event
