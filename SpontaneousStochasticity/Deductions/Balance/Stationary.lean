module

public import SpontaneousStochasticity.Statements.Defs.Yaglom.H1Pair
public import SpontaneousStochasticity.Statements.Defs.IsViscousPathFamily
public import SpontaneousStochasticity.Statements.Defs.Yaglom.IsWholeSpaceWeakResolvent
public import SpontaneousStochasticity.Statements.Defs.Yaglom.OccupationIntegral
public import SpontaneousStochasticity.Statements.Defs.Yaglom.RightZero
public import SpontaneousStochasticity.Statements.Defs.Yaglom.TotalDissipation
public import SpontaneousStochasticity.Statements.Defs.IsInviscidLimitFamily
public import SpontaneousStochasticity.Statements.Defs.HasPathGeneratorValue
import SpontaneousStochasticity.Coverage.Stationary.Mean
public import SpontaneousStochasticity.Interfaces.Invariance
public import SpontaneousStochasticity.Interfaces.Scalar
import MarkovProcess.Semigroup.Resolvent
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.Topology.UniformSpace.UniformApproximation
public import SpontaneousStochasticity.Interfaces.Energyform
import SpontaneousStochasticity.DissipationTheorem.PathFamilies
import SpontaneousStochasticity.Invariance.ViscousContinuity
import SpontaneousStochasticity.Killedgraph.Generator
import SpontaneousStochasticity.Markov.PathMeasurability
import SpontaneousStochasticity.Markov.PathRestart
import SpontaneousStochasticity.Interfaces.Markov
import MarkovProcess.Continuity.DenseTimeContinuousExtension
import MarkovProcess.Path.Stopping
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Measure.HasOuterApproxClosedProd
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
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

/-! # Stationary graph resolvents and their viscous energy limits -/

public section

namespace SpontaneousStochasticity.Deductions.Balance

open Yaglom

open Algsuperdiff.Frozen.Assumptions DivergenceFormProcess.Form Filter Homogenization
  MarkovProcess MeasureTheory TopologicalSpace ZeroTraceSobolev
open Interfaces.Closed Interfaces.Event Interfaces.Oplimit
open scoped Distributions ENNReal NNReal Topology

open MarkovProcess.Semigroup

private theorem eventGraph_memLp_volume {d : ℕ} (u : WholeL2 d) : MemLp (⇑u) 2 volume := by
  simpa only [Measure.restrict_univ] using Lp.memLp u

private theorem eventGraph_pairing_loss {d : ℕ} (lam : ℝ) (f u : WholeL2 d) :
    totalDissipation u (lam • u - f) = (∫ x, f x * u x) - lam * ‖u‖^2 := by
  have huvU := (Lp.coeFn_sub (lam • u) f).trans <|
    (Lp.coeFn_smul lam u).mono fun x hx => congrArg (fun y : ℝ => y - f x) hx
  have huv : (⇑(lam • u - f)) =ᵐ[volume] (fun x => (lam • ⇑u) x - f x) := by
    simpa only [Measure.restrict_univ] using huvU
  have he : (∫ x, u x * (lam • u - f) x) =
      ∫ x, lam * (u x * u x) - f x * u x := by
    apply integral_congr_ae
    filter_upwards [huv] with x hx
    change (lam • u - f) x = lam * u x - f x at hx
    rw [hx]
    ring
  have hsq : Integrable (fun x => u x * u x) :=
    (eventGraph_memLp_volume u).integrable_mul (eventGraph_memLp_volume u)
  have hfu : Integrable (fun x => f x * u x) :=
    (eventGraph_memLp_volume f).integrable_mul (eventGraph_memLp_volume u)
  have hs : (∫ x, u x * u x) = ‖u‖^2 := by
    calc
      _ = ∫ x, u x * u x ∂(volume.restrict (Set.univ : Set (Vec d))) := by
        simp only [Measure.restrict_univ]
      _ = inner ℝ u u := (scalarInner_eq_integral u u).symm
      _ = _ := real_inner_self_eq_norm_sq _
  unfold totalDissipation scalarProduct
  rw [he, integral_sub (hsq.const_mul lam) hfu,
    integral_const_mul, hs, neg_sub]

open Interfaces.Energyform
open Set
open scoped RealInnerProductSpace

variable {d : ℕ}

/-- The weak energy identity passes to any strong limit of viscous resolvents.
The pairing is evaluated using the continuous linear functional represented by
the datum in real whole-space L². -/
private theorem stationary_energy_tendsto (res : Interfaces.Energyform.dissResolventStmt) (hd : 2 ≤ d) {gamma : ℝ}
    (hg : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32) (j : OmegaReg d gamma)
    (lam : PositiveShift) (f u : ScalarL2 (Set.univ : Set (Vec d)))
    (uNu : Ioi (0 : ℝ) → ScalarL2 (Set.univ : Set (Vec d)) ×
      Lp (EuclideanSpace ℝ (Fin d)) 2 (volume : Measure (Vec d)))
    (hweak : ∀ nu, isWholeSpaceWeakResolvent hg j nu lam f (uNu nu))
    (hconv : Tendsto (fun nu => (uNu nu).1)
      (comap Subtype.val (𝓝[>] (0 : ℝ))) (𝓝 u)) :
    Tendsto (fun nu => nu.1 * ‖(uNu nu).2‖ ^ 2)
      (comap Subtype.val (𝓝[>] (0 : ℝ)))
      (𝓝 ((∫ x, f x * u x) - (lam : ℝ) * ‖u‖ ^ 2)) := by
  have hp (v : ScalarL2 (Set.univ : Set (Vec d))) :
      inner ℝ f v = ∫ x, f x * v x := by
    rw [scalarInner_eq_integral, Measure.restrict_univ]
  rw [← hp]
  have hpair := ((InnerProductSpace.toDual ℝ _ f).continuous.tendsto u).comp hconv
  have h := hpair.sub ((hconv.norm.pow 2).const_mul (lam : ℝ))
  refine h.congr fun nu => ?_
  change inner ℝ f (uNu nu).1 - (lam : ℝ) * ‖(uNu nu).1‖ ^ 2 = _
  rw [hp]
  have he := res.2.2 d hd gamma hg j nu lam lam.2 f
    (uNu nu) (hweak nu)
  linarith only [he]

private theorem limit_path_continuous (hd : 2 ≤ d) {gamma : ℝ}
    (hg : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32) {P : ProbabilityMeasure (ShellSequence d)}
    {A : Set (ShellSequence d)} {hAreg : A ⊆ OmegaReg d gamma} {L : A → Vec d → PathLaw d}
    (hL : IsInviscidLimitFamily P (Viscous.livePathLawFor hd hg) A hAreg L) (k : A) :
    Continuous (L k) := by
  let : MetricSpace (ContinuousPath (Vec d)) := TopologicalSpace.metrizableSpaceMetric _
  let e := LevyProkhorov.probabilityMeasureHomeomorph (Ω := ContinuousPath (Vec d))
  let ν (n : ℕ) : PosReal := ⟨1 / ((n : ℝ) + 1), by positivity⟩
  let V (n : ℕ) := Viscous.livePathLawFor hd hg ⟨k.1, hAreg k.2⟩ (ν n)
  have hν : Tendsto (fun n => (ν n).1) atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hc (n : ℕ) : Continuous (V n) := Invariance.diss_viscous_pathLaw_continuous hd hg _ (ν n)
  have hu (K : Set (Vec d)) (hK : IsCompact K) :
      TendstoUniformlyOn (fun n => e ∘ V n) (e ∘ L k) atTop K := by
    apply Metric.tendstoUniformlyOn_iff.mpr
    intro ε hε
    obtain ⟨δ, hδ, hclose⟩ := hL.2.2.2 k K hK ε hε
    filter_upwards [hν.eventually_lt_const hδ] with n hn x hx
    rw [dist_comm]
    exact hclose (ν n) hn x hx
  exact e.isEmbedding.continuous_iff.mpr
    ((tendstoLocallyUniformly_iff_forall_isCompact.mpr hu).continuous
      (Eventually.of_forall fun n => e.continuous.comp (hc n)).frequently)

private theorem stationary_laplace_tendsto
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {S : StronglyContinuousContractionSemigroup E}
    {V : PosReal → StronglyContinuousContractionSemigroup E}
    (lam : PositiveShift) (f : E)
    (h : ∀ t : ℝ≥0, 0 < t → Tendsto (fun nu => V nu t f) rightZero (𝓝 (S t f))) :
    Tendsto (fun nu => (V nu).resolvent lam f) rightZero (𝓝 (S.resolvent lam f)) := by
  let : rightZero.IsCountablyGenerated := by unfold rightZero; infer_instance
  simp only [StronglyContinuousContractionSemigroup.resolvent_apply]
  apply tendsto_integral_filter_of_dominated_convergence
    (fun t : ℝ => Real.exp (-(lam : ℝ) * t) * ‖f‖)
  · exact .of_forall fun nu => ((V nu).integrableOn_laplaceIntegrand lam.2 f).aestronglyMeasurable
  · exact .of_forall fun nu => ae_of_all _ fun t => (V nu).norm_laplaceIntegrand_le lam f t
  · exact (exp_neg_integrableOn_Ioi 0 lam.2).mul_const _
  · filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioi] with t ht
    have ht' : 0 < t := ht
    exact (h t.toNNReal (by exact_mod_cast Real.toNNReal_pos.mpr ht')).const_smul _

/-- The occupation mean is the unique shifted path graph resolvent, and the
whole-space weak resolvents converge to it with their energy limit. -/
theorem stationary_graph_resolvent (res : Interfaces.Energyform.dissResolventStmt) {d : ℕ} (hd : 2 ≤ d) {gamma : ℝ}
    (hg : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32) (P : ProbabilityMeasure (ShellSequence d))
    (viscous : OmegaReg d gamma → PosReal → Vec d → PathLaw d)
    (hviscous : ∀ j nu, IsViscousPathFamily hg j nu (viscous j nu))
    {A : Set (ShellSequence d)} (hAreg : A ⊆ OmegaReg d gamma)
    (L : A → Vec d → PathLaw d) (hL : IsInviscidLimitFamily P viscous A hAreg L)
    (k : A) (lam : PosReal) (f : WholeL2 d)
    (invariance : Interfaces.Invariance.dissInvarianceIiStmt)
    (dissipation : Interfaces.Scalar.dissipationIiStmt) :
    ∃ (u : WholeL2 d) (w : PosReal → H1Pair d),
      HasPathGeneratorValue (L k) ⊤ u (lam.1 • u - f) ∧
      (∀ u' : WholeL2 d, HasPathGeneratorValue (L k) ⊤ u' (lam.1 • u' - f) → u' = u) ∧
      ((⇑u) =ᵐ[volume] fun x => ∫ p, occupationIntegral Set.univ lam.1 (⇑f) p ∂(L k x).toMeasure) ∧
      (∀ nu, IsWholeSpaceWeakResolvent hg ⟨k.1, hAreg k.2⟩ nu lam.1 f (w nu) ∧
        ∀ w' : H1Pair d, IsWholeSpaceWeakResolvent hg ⟨k.1, hAreg k.2⟩ nu lam.1 f w' → w' = w nu) ∧
      Tendsto (fun nu => (w nu).1) rightZero (𝓝 u) ∧
      Integrable (fun x => f x * u x) ∧ Integrable (fun x => u x * (lam.1 • u - f) x) ∧
      totalDissipation u (lam.1 • u - f) = (∫ x, f x * u x) - lam.1 * ‖u‖^2 ∧
      Tendsto (fun nu => nu.1 * ‖(w nu).2‖^2) rightZero
        (𝓝 (totalDissipation u (lam.1 • u - f))) := by
  have hcanon := DissipationTheorem.dissipation_viscousFamily_eq hd hg hviscous
  subst viscous
  let j : OmegaReg d gamma := ⟨k.1, hAreg k.2⟩
  let shift : PositiveShift := ⟨lam.1, lam.2⟩
  obtain ⟨_, hInv⟩ := invariance.1 d hd gamma hg
  have hm := Markov.measurable_selected_of_continuous
    (limit_path_continuous hd hg hL k)
  obtain ⟨hvisS, hlimS⟩ := invariance.2 d hd gamma hg
  obtain ⟨S, hS, _⟩ := hlimS P A hAreg L hL k
  choose SV hSV using hvisS j
  let u := S.resolvent shift f
  have hgraph := fun v => Killedgraph.killedgraph_resolvent_iff S
    (fun g => (hS g).1) shift f v
  choose w hw using fun nu => (res.1 d hd gamma hg j nu lam.1 lam.2 f).exists
  have hrepr (nu : PosReal) : (w nu).1 = (SV nu).resolvent shift f :=
    (res.2.1 d hd gamma hg j nu lam.1 lam.2 f (w nu) (hw nu) (SV nu) (hSV nu).1).2
  have htime (t : ℝ≥0) (ht : 0 < t) :
      Tendsto (fun nu => SV nu t f) rightZero (𝓝 (S t f)) :=
    (dissipation d hd gamma hg P A hAreg L hL k f t ht (fun t => S t f) (hS f).1).1
      (fun nu t => SV nu t f) (fun nu => ((hSV nu).1 f).1)
  have hconv := (stationary_laplace_tendsto shift f htime).congr (fun nu => (hrepr nu).symm)
  have he := stationary_energy_tendsto res hd hg j shift f u w hw hconv
  have hLoss := eventGraph_pairing_loss lam.1 f u
  refine ⟨u, w, (hgraph u).mpr rfl, fun v hv => (hgraph v).mp hv,
    Coverage.stationary_resolvent_eq_mean hm (hInv P A hAreg L hL k) S hS shift f,
    fun nu => ⟨hw nu, ?_⟩, hconv,
    (eventGraph_memLp_volume f).integrable_mul (eventGraph_memLp_volume u),
    (eventGraph_memLp_volume u).integrable_mul (eventGraph_memLp_volume (lam.1 • u - f)),
    hLoss, hLoss.symm ▸ he⟩
  intro w' hw'
  obtain ⟨z, _, hz⟩ := res.1 d hd gamma hg j nu lam.1 lam.2 f
  exact (hz w' hw').trans (hz (w nu) (hw nu)).symm

end SpontaneousStochasticity.Deductions.Balance
