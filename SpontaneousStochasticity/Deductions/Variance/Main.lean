module

public import SpontaneousStochasticity.Interfaces.Markov
public import SpontaneousStochasticity.Deductions.Spreading.Positive
public import SpontaneousStochasticity.Interfaces.Coverage.Stationary
public import SpontaneousStochasticity.Viscous.Assembly.Law
public import SpontaneousStochasticity.Statements.Defs.IsInviscidLimitFamily
public import SpontaneousStochasticity.Rigidity.Order
public import SpontaneousStochasticity.Statements.Defs.DirichletTrial
public import MarkovProcess.Path.Shift
import SpontaneousStochasticity.Coverage.Stationary.Limit
import SpontaneousStochasticity.Coverage.Stationary.Rigidity
import SpontaneousStochasticity.Deductions.Graph.Events
import SpontaneousStochasticity.Deductions.Variance.Density
import SpontaneousStochasticity.DissipationTheorem.LocalConstants
import SpontaneousStochasticity.DissipationTheorem.PathFamilies
import SpontaneousStochasticity.Markov.PathMeasurability
import SpontaneousStochasticity.Markov.PathRestart
import MarkovProcess.Continuity.DenseTimeContinuousExtension
import MarkovProcess.Path.Stopping
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Measure.HasOuterApproxClosedProd
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import SpontaneousStochasticity.Interfaces.Markov
import SpontaneousStochasticity.SelectionGrid.CubeLimits
import SpontaneousStochasticity.Interfaces.Tight
import SpontaneousStochasticity.Classical.Tightness
import SpontaneousStochasticity.Classical.CubeGeometry
import MarkovProcess.Path.Exhaustion
import SpontaneousStochasticity.Contain.Oscillation
import SpontaneousStochasticity.Resolvent.Weak
import SpontaneousStochasticity.Resolvent.MaxPrinciple
import SpontaneousStochasticity.Trace.Density
import SpontaneousStochasticity.Viscous.Data.Series
import Homogenization.CoarseGraining.ThetaEllipticity
import SpontaneousStochasticity.Contain.HalfCube
import SpontaneousStochasticity.Contain.DecayArithmetic
import SpontaneousStochasticity.Contain.MoserLocal
import Algsuperdiff.StochasticProcess.Common.DivergenceForm.ScalarWeakSolutionRestriction
import MarkovProcess.Path.ExitTimeShift
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.UniformSpace.CompactConvergence
import SpontaneousStochasticity.Gauge.Covariance
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Algsuperdiff.StochasticProcess.Common.DivergenceForm.WholeSpace.ExitMeanValueIdentificationGreen
import SpontaneousStochasticity.Tight.GridSelection
import SpontaneousStochasticity.Modulus.StreamBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import SpontaneousStochasticity.Tight.Event
import SpontaneousStochasticity.Tight.TimeGrid
import Mathlib.Data.Finset.Lattice.Fold
import SpontaneousStochasticity.Scale.Path
import SpontaneousStochasticity.Viscous.Assembly.LawCovariance
import SpontaneousStochasticity.Viscous.Tests.Uniqueness
import SpontaneousStochasticity.Markov.TestError
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.Order.Filter.AtTopBot.Archimedean
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
import SpontaneousStochasticity.Viscous.Assembly.PathLawMeasurable
import SpontaneousStochasticity.Closed.EventSupport
import SpontaneousStochasticity.Reversal.Evaluation
import SpontaneousStochasticity.Statements.Defs.IsInviscidLimitFamily
import SpontaneousStochasticity.Statements.Defs.IsViscousPathFamily
import SpontaneousStochasticity.Statements.Defs.InviscidSpreadingLength
import SpontaneousStochasticity.Shell.Actions
import Homogenization.Ambient.Euclidean
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.MeasureTheory.Measure.GiryMonad
import SpontaneousStochasticity.Interfaces.Tailroot
import SpontaneousStochasticity.Shell.SampleSpace
import Algsuperdiff.Section5.Support.SolutionCoefficientContinuity
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Data.EReal.Inv
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.Probability.Kernel.MeasurableIntegral
import SpontaneousStochasticity.Deductions.Compact.StrongLimit
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Probability.Kernel.Composition.IntegralCompProd

/-! # Stationary dissipation for both stream signs -/

public section

namespace SpontaneousStochasticity.Deductions.Variance

open Algsuperdiff.Frozen.Assumptions Coverage Filter Homogenization MarkovProcess
  MarkovProcess.Semigroup MeasureTheory ProbabilityTheory Set
open Interfaces.Invariance
open scoped ENNReal NNReal Topology

private theorem resolvent_convergence {d : ℕ} (hI : dissInvarianceIiStmt)
    (hd : 2 ≤ d) {gamma : ℝ} (hg : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32)
    {P : ProbabilityMeasure (ShellSequence d)} {A : Set (ShellSequence d)}
    {hreg : A ⊆ OmegaReg d gamma} {L : A → Vec d → PathLaw d}
    (hL : IsInviscidLimitFamily P (Viscous.livePathLawFor hd hg) A hreg L)
    (j : A) (lam : PositiveShift) (f : ScalarL2 (univ : Set (Vec d)))
    (S : StronglyContinuousContractionSemigroup (ScalarL2 (univ : Set (Vec d))))
    (V : Ioi (0 : ℝ) → StronglyContinuousContractionSemigroup (ScalarL2 (univ : Set (Vec d))))
    (hS : isWholeSpacePathSemigroup (L j) S)
    (hV : ∀ nu, isWholeSpacePathSemigroup (Viscous.livePathLawFor hd hg ⟨j.1, hreg j.2⟩ nu) (V nu)) :
    Tendsto (fun nu => (V nu).resolvent lam f)
      (comap Subtype.val (𝓝[>] (0 : ℝ))) (𝓝 (S.resolvent lam f)) := by
  let l := comap (Subtype.val : Ioi (0 : ℝ) → ℝ) (𝓝[>] (0 : ℝ))
  have : l.IsCountablyGenerated := Filter.comap.isCountablyGenerated _ _
  have horbit (t : ℝ≥0) (ht : 0 < t) : Tendsto (fun nu => V nu t f) l (𝓝 (S t f)) :=
    ((Deductions.Compact.dissipationIi hI d hd gamma hg P A hreg L hL j f t ht
      (fun s => S s f) (hS f).1).1 (fun nu s => V nu s f) (fun nu => (hV nu f).1))
  simp only [StronglyContinuousContractionSemigroup.resolvent_apply]
  apply tendsto_integral_filter_of_dominated_convergence
    (fun t : ℝ => Real.exp (-(lam : ℝ) * t) * ‖f‖)
  · exact .of_forall fun nu => ((V nu).integrableOn_laplaceIntegrand lam.2 f).aestronglyMeasurable
  · exact .of_forall fun nu => ae_of_all _ fun t => (V nu).norm_laplaceIntegrand_le lam f t
  · exact (exp_neg_integrableOn_Ioi 0 lam.2).mul_const _
  · filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioi] with t ht
    have ht' : 0 < t := ht
    exact (horbit t.toNNReal (Real.toNNReal_pos.mpr ht')).const_smul _

/-- Proposition 11.1. The viscosity-weighted energy converges to the
integrated discounted occupation variance, which is positive for every
nonzero real L² datum. -/
theorem resolventDissipationStmt_holds
    (h_invariance : dissInvarianceIiStmt)
    (h_resolvent : Interfaces.Energyform.dissResolventStmt)
    (h_restart : Interfaces.Markov.deterministicRestartStmt)
    (h_rigidity : Spreading.rigidityInput) :
    Interfaces.Coverage.resolventDissipationStmt := by
  classical
  intro d hd cstar hcstar
  let : NeZero d := ⟨by omega⟩
  obtain ⟨g₀, hg₀, hcap, hrigid⟩ := h_rigidity d hd cstar hcstar
  refine ⟨⟨g₀, hg₀, hcap⟩, ?_⟩
  intro gamma hgamma P hP hg viscous hV A hAreg L hL
  have he := DissipationTheorem.dissipation_viscousFamily_eq hd hg hV
  subst viscous
  obtain ⟨R, hRm, hRf, hRreg, hR⟩ := hrigid gamma hgamma.1 hgamma.2 P hP
  let B := A ∩ (R ∩ ShellField.negateSequence ⁻¹' R)
  obtain ⟨hBs, hBm, hBf⟩ := Graph.signed_intersection hP hL.1 hL.2.1 hL.2.2.1 hRm hRf
  refine ⟨B, inter_subset_left, hBm, hBf, hBs, ?_⟩
  intro j hj flow hsign lam hlam L2 f hf O mean secondMoment var
  let shift : PositiveShift := ⟨lam, hlam⟩
  let k : OmegaReg d gamma := ⟨flow.1, hAreg flow.2⟩
  have hflow : flow.1 ∈ R := hsign.elim (fun h => h ▸ hj.2.1) (fun h => h ▸ hj.2.2)
  have hk : (⟨flow.1, hRreg hflow⟩ : OmegaReg d gamma) = k := Subtype.ext rfl
  obtain ⟨hcont, hrestarts⟩ := h_restart hd hg hL flow
  have hm := Markov.measurable_selected_of_continuous hcont
  obtain ⟨_, hInv⟩ := h_invariance.1 d hd gamma hg
  have hI := hInv P A hAreg L hL flow
  obtain ⟨hvisS, hlimS⟩ := h_invariance.2 d hd gamma hg
  let S := (hlimS P A hAreg L hL flow).exists.choose
  have hS := (hlimS P A hAreg L hL flow).exists.choose_spec
  let SV (nu : Ioi (0 : ℝ)) := (hvisS k nu).exists.choose
  have hSV (nu : Ioi (0 : ℝ)) := (hvisS k nu).exists.choose_spec
  let u := S.resolvent shift f
  have hmean : (⇑u) =ᵐ[volume] mean := stationary_resolvent_eq_mean hm hI S hS shift f
  have hOcc := stationary_measurable_occupation shift (Lp.stronglyMeasurable f).measurable
  obtain ⟨ha, hi, hbound⟩ := stationary_occupation_bound hm hI shift f
  obtain ⟨hmem, hq, _⟩ := stationary_fiber_moments hm hOcc hi
  have hbound' : (∫ x, secondMoment x) ≤ lam⁻¹ ^ 2 * ‖f‖ ^ 2 :=
    (Measure.integral_compProd hi).symm.le.trans hbound
  have ha' := Measure.ae_ae_of_ae_compProd ha
  have hfib : ∀ᵐ x ∂volume,
      (∀ᵐ w : ContinuousPath (Vec d) ∂(L flow x).toMeasure,
        IntegrableOn (fun t : ℝ => Real.exp (-lam * t) * f (w t.toNNReal)) (Ici 0)) ∧
        Integrable O (L flow x).toMeasure ∧
        Integrable (fun w => O w ^ 2) (L flow x).toMeasure := by
    filter_upwards [ha', hmem] with x hx hmx
    exact ⟨hx, hmx.integrable (by norm_num : (1 : ℝ≥0∞) ≤ 2), hmx.integrable_sq⟩
  obtain ⟨hvar, hLoss⟩ := integrated_variance hcont hm hI hrestarts S hS shift f
  let uNu (nu : Ioi (0 : ℝ)) := (h_resolvent.1 d hd gamma hg k nu lam hlam f).exists.choose
  have hweak (nu : Ioi (0 : ℝ)) := (h_resolvent.1 d hd gamma hg k nu lam hlam f).exists.choose_spec
  have hrepr (nu : Ioi (0 : ℝ)) : (uNu nu).1 = (SV nu).resolvent shift f :=
    (h_resolvent.2.1 d hd gamma hg k nu lam hlam f (uNu nu) (hweak nu) (SV nu) (hSV nu)).2
  have hconv := (resolvent_convergence h_invariance hd hg hL flow shift f S SV hS hSV).congr
    (fun nu => (hrepr nu).symm)
  have henergy := stationary_energy_tendsto hd hg k shift f u uNu hweak hconv
  refine ⟨hfib, hq, hbound', hvar, u, uNu, hmean, hweak, henergy, hLoss, ?_⟩
  have hn : 0 ≤ lam * ∫ x, var x :=
    mul_nonneg hlam.le (integral_nonneg (fun x => variance_nonneg O (L flow x).toMeasure))
  by_contra! hnp
  have hzero := le_antisymm hnp hn
  rw [hLoss, hzero] at henergy
  apply hf
  apply stationary_datum_eq_zero_of_resolvent_eq_zero S shift f
  apply DissipationTheorem.dissipation_eq_zero_of_cube_constants (show 0 < d by omega) u
  intro M
  obtain ⟨v, J, hJ, hload, hc, hv⟩ :=
    stationary_cube_current_limits hd hg k shift f u uNu hweak hconv henergy M
  have hu : MemL2On (SpontaneousStochasticity.triadicCube d M : Set (Vec d)) (⇑u) :=
    (Lp.memLp u).mono_measure (Measure.restrict_mono (subset_univ _) le_rfl)
  exact (hR flow.1 hflow M false v J (⇑u) hu
    (fun nu => by simpa only [hk, Bool.false_eq_true, ite_false] using hJ nu)
    ⟨2 * ‖f‖, hload⟩ hc hv).1

end SpontaneousStochasticity.Deductions.Variance
