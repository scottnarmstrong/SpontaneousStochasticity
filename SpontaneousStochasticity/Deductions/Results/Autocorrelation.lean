module

public import SpontaneousStochasticity.Deductions.Results.Invariance
public import SpontaneousStochasticity.Deductions.Compact.Pair
public import SpontaneousStochasticity.Deductions.Event.Selection
public import SpontaneousStochasticity.LimitSelection.InviscidFamily

public import SpontaneousStochasticity.Deductions.Compact.StrongLimit
public import SpontaneousStochasticity.Interfaces.Autocorr
public import SpontaneousStochasticity.Interfaces.Event
public import SpontaneousStochasticity.Interfaces.Selectroot
import all SpontaneousStochasticity.Autocorr.Annealed

/-! # Fixed-time scalar convergence and annealed autocorrelation -/

public section

namespace SpontaneousStochasticity.Deductions.Results

open Algsuperdiff.Frozen.Assumptions Homogenization MarkovProcess MarkovProcess.Semigroup
open MeasureTheory Set Interfaces.Autocorr Interfaces.Event
open Interfaces.Invariance Interfaces.Selectroot Scale Autocorr _root_.SpontaneousStochasticity.Deductions.Compact
open scoped ENNReal NNReal

variable {d : ℕ} {gamma cstar : ℝ} {P : ProbabilityMeasure (ShellSequence d)}

private theorem viscous_autocorrelation (hd : 2 ≤ d) (hg : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32)
    (hP : ShellLaw d gamma cstar P) (nu : {v : ℝ // 0 < v}) (T : ℝ≥0)
    (f : ScalarL2 (Set.univ : Set (Vec d)))
    (S : OmegaReg d gamma → StronglyContinuousContractionSemigroup (ScalarL2 (Set.univ : Set (Vec d))))
    (hS : ∀ j, isWholeSpacePathSemigroup (Viscous.livePathLawFor hd hg j nu) (S j)) :
    let μ := P.toMeasure.comap (Subtype.val : OmegaReg d gamma → ShellSequence d)
    let L := fun j : OmegaReg d gamma => Viscous.livePathLawFor hd hg j nu
    Integrable (fun j => ‖S j T f‖ ^ 2) μ ∧ Integrable (autocorrConditionalPair L T f) μ ∧
      (∫ j, ‖S j T f‖ ^ 2 ∂μ) = ∫ j, autocorrConditionalPair L T f j ∂μ := by
  intro μ L
  let : IsProbabilityMeasure μ := Cellprob.cellprob_isProbabilityMeasure_regular P hP
  have hL : Measurable (Function.uncurry L) := by
    apply Measurable.subtype_mk
    exact Reversal.measurable_reversal_toMeasure ((viscousLaws.2 d hd gamma hg nu).1)
  apply pair_identity_of_covariance L T μ hL
    Gauge.translateOmegaReg (Cellprob.cellprob_measurePreserving_translateOmegaReg P hP) _ S hS f
  intro x
  exact ae_of_all _ fun j => by
    simpa only [zero_add] using viscousPathLaw_translate hd hg j nu x 0

private theorem inviscid_autocorrelation (h_cov : limitCovarianceCStmt)
    (hd : 2 ≤ d) (hg : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32)
    (hP : ShellLaw d gamma cstar P)
    {A B : Set (ShellSequence d)} {hAreg : A ⊆ OmegaReg d gamma} {hBreg : B ⊆ OmegaReg d gamma}
    {L : A → Vec d → PathLaw d} {L' : B → Vec d → PathLaw d}
    {V : OmegaReg d gamma → {v : ℝ // 0 < v} → Vec d → PathLaw d}
    (hV : ∀ j nu, IsViscousPathFamily hg j nu (V j nu))
    (hB : IsInviscidLimitFamily P V B hBreg L')
    (a : ℝ) (threshold : ℤ → ℕ+ → ShellSequence d → ℝ≥0∞)
    (exitEvents : ℤ → ℕ+ → Set (ShellSequence d))
    (hHm : MeasurableSet (omegaStar gamma a B threshold exitEvents))
    (hHfull : P.toMeasure (omegaStar gamma a B threshold exitEvents) = 1)
    (hA : IsInviscidLimitFamily P (Viscous.livePathLawFor hd hg) A hAreg L)
    (T : ℝ≥0) (f : ScalarL2 (Set.univ : Set (Vec d)))
    (S : A → StronglyContinuousContractionSemigroup (ScalarL2 (Set.univ : Set (Vec d))))
    (hS : ∀ j, isWholeSpacePathSemigroup (L j) (S j)) :
    let μ := P.toMeasure.comap (Subtype.val : A → ShellSequence d)
    Integrable (fun j => ‖S j T f‖ ^ 2) μ ∧ Integrable (autocorrConditionalPair L T f) μ ∧
      (∫ j, ‖S j T f‖ ^ 2 ∂μ) = ∫ j, autocorrConditionalPair L T f j ∂μ := by
  intro μ
  let : IsProbabilityMeasure μ := autocorr_sampleLaw_probability hA.2.1 hA.2.2.1
  have hsel : selectedOnEvent hd hg hAreg L :=
    fun j => LimitSelection.isSelectedPathLaw_of_isInviscidLimitFamily hd hg
      (fun a ν => ((viscousLaws.2 d hd gamma hg ν).2 a).1) hA j
  have hsel' : selectedOnEvent hd hg hBreg L' :=
    fun j => LimitSelection.isSelectedPathLaw_of_isInviscidLimitFamily hd hg hV hB j
  have hL : Measurable (Function.uncurry L) := by
    apply Measurable.subtype_mk
    exact Reversal.measurable_reversal_toMeasure (Event.selected_measurable viscousLaws hd hg hAreg L hsel)
  exact pair_identity_of_covariance L T μ hL translateOnEvent
    (autocorr_measurePreserving_translateOnEvent hP hA.2.1 hA.2.2.1)
    (autocorr_covariance_cond h_cov hd hg hP hA.2.1 hA.2.2.1
      a threshold exitEvents hHm hHfull hsel hsel') S hS f

/-- Proposition 2.18. At positive and zero viscosity, the annealed scalar energy
is the expected autocorrelation of the datum at the separation of two paths. -/
theorem autocorrelation : autocorrelationStmt := by
  intro d hd cstar hcstar
  obtain ⟨gSel, hsel⟩ := selectedFamily d hd cstar hcstar
  obtain ⟨c, C, delta, Creg, C₀, ep, gExit, hc, hC, _, hexit⟩ := centeredExit d hd cstar hcstar
  obtain ⟨a, _, hstar⟩ := limitEvent d hd cstar hcstar c C hc hC
  refine ⟨⟨min gSel.1 gExit.1, lt_min gSel.2.1 gExit.2.1,
    (min_le_left _ _).trans gSel.2.2⟩, ?_⟩
  intro gamma hg0 P hP hg viscous L2 f T _ mu hmu identity
  have hm : mu = P.toMeasure := hmu.elim id
    (fun h => h.trans (Shell.measurePreserving_negate hP).map_eq)
  subst mu
  constructor
  · intro nu S hS
    exact viscous_autocorrelation hd hg hP nu T f S hS
  · intro A hAreg L hA S hS
    have hgSel : 0 < gamma ∧ gamma ≤ gSel.1 := ⟨hg0.1, hg0.2.trans (min_le_left _ _)⟩
    have hgExit : 0 < gamma ∧ gamma ≤ gExit.1 := ⟨hg0.1, hg0.2.trans (min_le_right _ _)⟩
    obtain ⟨V, hV, B, hBreg, L', hB, _, _⟩ := hsel gamma hgSel P hP
    let threshold := centeredDyadicExitThreshold P hP delta Creg C₀ ep
    have hE := hexit gamma hgExit P hP
    have hth : ∀ m l, Measurable (threshold m l) := fun m l => (hE m l).1
    have htail : ∀ (m : ℤ) (l : ℕ+) (u : ℝ), 0 ≤ u →
        P.toMeasure {j | ENNReal.ofReal u < threshold m l j} ≤
          ENNReal.ofReal (C * Real.exp (-c * u)) :=
      fun m l => (hE m l).2.1
    classical
    choose D hD using fun m l => (hE m l).2.2
    obtain ⟨hHm, hHfull, _, _, _, _⟩ :=
      hstar gamma hg P hP B hB.2.1 hB.2.2.1 delta Creg C₀ ep hth htail D hD
    have huniq := (dissInvarianceIi.2 d hd gamma hg).2 P A hAreg L hA
    let S₀ : A → StronglyContinuousContractionSemigroup L2 := fun j => (huniq j).exists.choose
    have hS₀ : ∀ j, isWholeSpacePathSemigroup (L j) (S₀ j) :=
      fun j => (huniq j).exists.choose_spec
    have hEq : S₀ = S := funext fun j => (huniq j).unique (hS₀ j) (hS j)
    rw [← hEq]
    exact inviscid_autocorrelation limitCovarianceC hd hg hP hV hB a threshold D hHm hHfull hA T f S₀ hS₀

/-- Proposition 11.2: mean loss at dilated times. -/
theorem dissDilation : Interfaces.Coverage.dissDilationStmt :=
  Invariance.dissDilationStmt_holds dissInvarianceIi autocorrelation limitCovarianceA
    limitCovarianceB @Shell.shell_law viscousLaws

end SpontaneousStochasticity.Deductions.Results
