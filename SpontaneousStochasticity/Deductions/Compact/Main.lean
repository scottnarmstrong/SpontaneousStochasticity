module

public import SpontaneousStochasticity.Deductions.Compact.StrongLimit
public import SpontaneousStochasticity.Interfaces.Autocorr
public import SpontaneousStochasticity.Interfaces.Event
public import SpontaneousStochasticity.Interfaces.Selectroot
import SpontaneousStochasticity.Deductions.Compact.Pair
import all SpontaneousStochasticity.Autocorr.Annealed

/-! # Fixed-time scalar convergence and annealed autocorrelation -/

public section

namespace SpontaneousStochasticity.Deductions.Compact

open Algsuperdiff.Frozen.Assumptions Homogenization MarkovProcess MarkovProcess.Semigroup
open MeasureTheory Set Interfaces.Autocorr Interfaces.Event
open Interfaces.Invariance Interfaces.Selectroot Scale Autocorr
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
    exact Reversal.measurable_reversal_toMeasure (Viscous.measurable_uncurry_viscousPathLaw hd hg nu)
  apply pair_identity_of_covariance L T μ hL
    Gauge.translateOmegaReg (Cellprob.cellprob_measurePreserving_translateOmegaReg P hP) _ S hS f
  intro x
  exact ae_of_all _ fun j => by
    simpa only [zero_add] using Viscous.viscousPathLaw_translate hd hg j nu x 0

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
  have hL : Measurable (Function.uncurry L) := by
    apply Measurable.subtype_mk
    exact Reversal.measurable_reversal_toMeasure (Event.event_measurable_inviscid_family hd hg
      (Viscous.livePathLawFor_isViscousPathFamily hd hg) hA)
  have hsel := Event.event_selectedOnEvent_of_inviscid hd hg
    (Viscous.livePathLawFor_isViscousPathFamily hd hg) hA
  have hsel' := Event.event_selectedOnEvent_of_inviscid hd hg hV hB
  exact pair_identity_of_covariance L T μ hL translateOnEvent
    (autocorr_measurePreserving_translateOnEvent hP hA.2.1 hA.2.2.1)
    (autocorr_covariance_cond h_cov hd hg hP hA.2.1 hA.2.2.1
      a threshold exitEvents hHm hHfull hsel hsel') S hS f

/-- Proposition 2.18. At positive and zero viscosity, the annealed scalar energy
is the expected autocorrelation of the datum at the separation of two paths. -/
theorem autocorrelation (h_inv : dissInvarianceIiStmt)
    (h_cov : limitCovarianceCStmt) (h_event : limitEventStmt) (h_sel : selectionStmt)
    (h_exit : centeredExitEventExistsStmt) : autocorrelationStmt := by
  intro d hd cstar hcstar
  obtain ⟨gSel, hsel⟩ := h_sel d hd cstar hcstar
  obtain ⟨c, C, delta, Creg, C₀, ep, gExit, hc, hC, _, hexit⟩ := h_exit d hd cstar hcstar
  obtain ⟨a, _, hstar⟩ := h_event d hd cstar hcstar c C hc hC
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
    have huniq := (h_inv.2 d hd gamma hg).2 P A hAreg L hA
    let S₀ : A → StronglyContinuousContractionSemigroup L2 := fun j => (huniq j).exists.choose
    have hS₀ : ∀ j, isWholeSpacePathSemigroup (L j) (S₀ j) :=
      fun j => (huniq j).exists.choose_spec
    have hEq : S₀ = S := funext fun j => (huniq j).unique (hS₀ j) (hS j)
    rw [← hEq]
    exact inviscid_autocorrelation h_cov hd hg hP hV hB a threshold D hHm hHfull hA T f S₀ hS₀

end SpontaneousStochasticity.Deductions.Compact
