module

public import SpontaneousStochasticity.Autocorr.PairIntegral
public import SpontaneousStochasticity.Interfaces.Event
public import SpontaneousStochasticity.Interfaces.Selectroot
import SpontaneousStochasticity.Cellprob.RegularLaw
import SpontaneousStochasticity.Interfaces.Event
import SpontaneousStochasticity.Threshold.Admissibility
import SpontaneousStochasticity.Goodexit.ExitAtScale
import SpontaneousStochasticity.Goodexit.FiniteCube
import SpontaneousStochasticity.Goodexit.OneCube
import SpontaneousStochasticity.Goodexit.ExitProbability
import SpontaneousStochasticity.Goodexit.GoodCubeTorsion
import SpontaneousStochasticity.Model.OmegaReg.BorelCantelli
import SpontaneousStochasticity.Event.Hull
import SpontaneousStochasticity.Event.SelectedProperties
import SpontaneousStochasticity.Reversal.Evaluation
import SpontaneousStochasticity.Statements.Defs.IsInviscidLimitFamily
import SpontaneousStochasticity.Statements.Defs.IsViscousPathFamily
import SpontaneousStochasticity.Statements.Defs.InviscidSpreadingLength
import Homogenization.Ambient.Euclidean
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.MeasureTheory.Measure.GiryMonad
import SpontaneousStochasticity.Interfaces.Tailroot
import SpontaneousStochasticity.Shell.SampleSpace
import Algsuperdiff.Section5.Support.SolutionCoefficientContinuity
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Data.EReal.Inv
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.Probability.Kernel.MeasurableIntegral
import SpontaneousStochasticity.Shell.Actions
import SpontaneousStochasticity.Viscous.Assembly.LawCovariance
import SpontaneousStochasticity.Viscous.Assembly.PathLawMeasurable

/-! # Annealed autocorrelation for the viscous and inviscid families -/

public section

namespace SpontaneousStochasticity.Autocorr

open Algsuperdiff.Frozen.Assumptions Homogenization MarkovProcess MarkovProcess.Semigroup
open MeasureTheory Set Interfaces.Autocorr Interfaces.Event
open Interfaces.Invariance Interfaces.Selectroot Scale
open scoped ENNReal NNReal

variable {d : ℕ} {gamma cstar : ℝ} {P : ProbabilityMeasure (ShellSequence d)}

private theorem autocorr_sampleLaw_subtype {A : Set (ShellSequence d)}
    (hA : MeasurableSet A) (hfull : P.toMeasure A = 1) :
    MeasurePreserving (Subtype.val : A → ShellSequence d) (P.toMeasure.comap Subtype.val)
      P.toMeasure := by
  refine ⟨measurable_subtype_coe, ?_⟩
  rw [map_comap_subtype_coe hA]
  exact Measure.restrict_eq_self_of_ae_mem ((mem_ae_iff_prob_eq_one hA).2 hfull)

private theorem autocorr_sampleLaw_probability {A : Set (ShellSequence d)}
    (hA : MeasurableSet A) (hfull : P.toMeasure A = 1) :
    IsProbabilityMeasure (P.toMeasure.comap (Subtype.val : A → ShellSequence d)) := by
  refine ⟨?_⟩
  have he := (autocorr_sampleLaw_subtype hA hfull).measure_preimage MeasurableSet.univ.nullMeasurableSet
  simpa only [preimage_univ, measure_univ] using he

private noncomputable def translateOnEvent {A : Set (ShellSequence d)} (x : Vec d) (j : A) : A := by
  classical
  exact if h : ShellField.translateSequence x j.1 ∈ A then
    ⟨ShellField.translateSequence x j.1, h⟩ else j

private theorem translateOnEvent_coe {A : Set (ShellSequence d)}
    (x : Vec d) (j : A) (hj : ShellField.translateSequence x j.1 ∈ A) :
    (translateOnEvent x j).1 = ShellField.translateSequence x j.1 := by
  simp only [translateOnEvent, dite_eq_left hj]

private theorem autocorr_ae_translate_mem (hP : ShellLaw d gamma cstar P)
    {A B : Set (ShellSequence d)} (hA : MeasurableSet A) (hfullA : P.toMeasure A = 1)
    (hB : MeasurableSet B) (hfullB : P.toMeasure B = 1) (x : Vec d) :
    ∀ᵐ j : A ∂P.toMeasure.comap (Subtype.val : A → ShellSequence d),
      j.1 ∈ B ∧ ShellField.translateSequence x j.1 ∈ B := by
  have hj : ∀ᵐ j ∂P.toMeasure, j ∈ B := (mem_ae_iff_prob_eq_one hB).2 hfullB
  exact (autocorr_sampleLaw_subtype hA hfullA).quasiMeasurePreserving.ae
    (hj.and ((Shell.measurePreserving_translate hP x).quasiMeasurePreserving.ae hj))

private theorem autocorr_measurePreserving_translateOnEvent (hP : ShellLaw d gamma cstar P)
    {A : Set (ShellSequence d)} (hA : MeasurableSet A) (hfull : P.toMeasure A = 1) (x : Vec d) :
    MeasurePreserving (translateOnEvent (A := A) x)
      (P.toMeasure.comap Subtype.val) (P.toMeasure.comap Subtype.val) := by
  let v : A → ShellSequence d := Subtype.val
  let μ := P.toMeasure.comap v
  let τ := ShellField.translateSequence x
  let τA := translateOnEvent (A := A) x
  have hv : MeasurableEmbedding v := MeasurableEmbedding.subtype_coe hA
  have hτ : MeasurePreserving τ P.toMeasure P.toMeasure := Shell.measurePreserving_translate hP x
  have hm : Measurable τA := by
    apply hv.measurable_comp_iff.1
    classical
    have he : v ∘ τA = fun j : A => if τ (v j) ∈ A then τ (v j) else v j := by
      funext j
      by_cases hj : τ (v j) ∈ A
      · exact (translateOnEvent_coe x j hj).trans (ite_eq_left hj).symm
      · simp only [Function.comp_apply, τA, translateOnEvent, τ, v] at *
        rw [dite_eq_right hj, ite_eq_right hj]
    rw [he]
    exact Measurable.ite (hA.preimage (hτ.measurable.comp hv.measurable))
      (hτ.measurable.comp hv.measurable) hv.measurable
  refine ⟨hm, hv.map_injective ?_⟩
  have he : v ∘ τA =ᵐ[μ] τ ∘ v :=
    (autocorr_ae_translate_mem hP hA hfull hA hfull x).mono
      fun j hj => translateOnEvent_coe x j hj.2
  have hmap := (autocorr_sampleLaw_subtype hA hfull).map_eq
  change Measure.map v μ = P.toMeasure at hmap
  rw [Measure.map_map hv.measurable hm, Measure.map_congr he,
    ← Measure.map_map hτ.measurable hv.measurable, hmap, hτ.map_eq]

/-- At every positive viscosity, translation covariance and stationarity identify
the annealed energy with the conditional pair correlation. -/
theorem autocorr_viscous_pair (hd : 2 ≤ d) (hg : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32)
    (hP : ShellLaw d gamma cstar P) (nu : {v : ℝ // 0 < v}) (T : ℝ≥0)
    (f : Lp ℝ 2 (volume.restrict (Set.univ : Set (Vec d))))
    (S : OmegaReg d gamma → StronglyContinuousContractionSemigroup
      (Lp ℝ 2 (volume.restrict (Set.univ : Set (Vec d)))))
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
  apply autocorr_pair_integral L T μ hL
    Gauge.translateOmegaReg (Cellprob.cellprob_measurePreserving_translateOmegaReg P hP) _ S hS f
  intro x
  exact ae_of_all _ fun j => by
    simpa only [zero_add] using Viscous.viscousPathLaw_translate hd hg j nu x 0

/-- At every fixed translation the supplied limit laws obey the covariance identity
on the probability-one intersection with the selected laws and their translates. -/
private theorem autocorr_covariance_cond (h_cov : limitCovarianceCStmt)
    (hd : 2 ≤ d) (hg : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32)
    (hP : ShellLaw d gamma cstar P)
    {A B : Set (ShellSequence d)} {hAreg : A ⊆ OmegaReg d gamma} {hBreg : B ⊆ OmegaReg d gamma}
    {L : A → Vec d → PathLaw d} {L' : B → Vec d → PathLaw d}
    (hA : MeasurableSet A) (hfullA : P.toMeasure A = 1)
    (a : ℝ) (threshold : ℤ → ℕ+ → ShellSequence d → ℝ≥0∞)
    (exitEvents : ℤ → ℕ+ → Set (ShellSequence d))
    (hHm : MeasurableSet (omegaStar gamma a B threshold exitEvents))
    (hHfull : P.toMeasure (omegaStar gamma a B threshold exitEvents) = 1)
    (hL : selectedOnEvent hd hg hAreg L) (hL' : selectedOnEvent hd hg hBreg L') (x : Vec d) :
    ∀ᵐ j : A ∂P.toMeasure.comap (Subtype.val : A → ShellSequence d),
      (L j x).map (affinePullbackPath x 1 1) = L (translateOnEvent x j) 0 := by
  let H := omegaStar gamma a B threshold exitEvents
  have hHsub : H ⊆ B := Event.event_omegaStar_subset_occ gamma a B threshold exitEvents
  let hHreg : H ⊆ OmegaReg d gamma := hHsub.trans hBreg
  let LH : H → Vec d → PathLaw d := fun j => L' ⟨j.1, hHsub j.2⟩
  have hLH : selectedOnEvent hd hg hHreg LH := fun j => hL' ⟨j.1, hHsub j.2⟩
  filter_upwards [autocorr_ae_translate_mem hP hA hfullA hHm hHfull x,
    autocorr_ae_translate_mem hP hA hfullA hA hfullA x] with j hj hjA
  have h₁ : L j x = LH ⟨j.1, hj.1⟩ x :=
    Event.event_selectedOnEvent_agree hd hg hL hL' j.2 (hHsub hj.1) x
  have h₂ : L (translateOnEvent x j) 0 = LH ⟨ShellField.translateSequence x j.1, hj.2⟩ 0 := by
    have h := Event.event_selectedOnEvent_agree hd hg hL hL' hjA.2 (hHsub hj.2) 0
    simpa only [translateOnEvent, dite_eq_left hjA.2] using h
  have hc := h_cov hd gamma a hg B threshold exitEvents
    hHreg LH hLH ⟨j.1, hj.1⟩ x hj.2 0
  rw [h₁, h₂]
  simpa only [zero_add, affinePullbackLaw] using hc

/-- The selected-law pair formula for an arbitrary supplied inviscid family. -/
theorem autocorr_limit_pair_cond (h_cov : limitCovarianceCStmt)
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
    (T : ℝ≥0) (f : Lp ℝ 2 (volume.restrict (Set.univ : Set (Vec d))))
    (S : A → StronglyContinuousContractionSemigroup
      (Lp ℝ 2 (volume.restrict (Set.univ : Set (Vec d)))))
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
  exact autocorr_pair_integral L T μ hL translateOnEvent
    (autocorr_measurePreserving_translateOnEvent hP hA.2.1 hA.2.2.1)
    (autocorr_covariance_cond h_cov hd hg hP hA.2.1 hA.2.2.1
      a threshold exitEvents hHm hHfull hsel hsel') S hS f

end SpontaneousStochasticity.Autocorr
