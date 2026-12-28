module

public import SpontaneousStochasticity.Statements.Defs.IsInviscidLimitFamily
public import SpontaneousStochasticity.PathResults.Interfaces.Laws
import SpontaneousStochasticity.Deductions.Invariance.Limit
import SpontaneousStochasticity.Markov.TestError
import SpontaneousStochasticity.Interfaces.Markov
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.Order.Filter.AtTopBot.Archimedean
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
import SpontaneousStochasticity.Viscous.Assembly.PathLawMeasurable
import SpontaneousStochasticity.Markov.PathMeasurability
import SpontaneousStochasticity.Markov.PathRestart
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
import SpontaneousStochasticity.Markov.FiniteRestart
import MarkovProcess.Restart.CountableStoppingRestartMeasure
import MarkovProcess.Path.StoppingTimeDyadicCeiling
import Mathlib.MeasureTheory.Integral.DominatedConvergence

import Mathlib.Topology.UniformSpace.HeineCantor
import Mathlib.Probability.Kernel.MeasurableLIntegral

/-! # Restart of locally uniform limits of viscous path laws -/

public section

namespace SpontaneousStochasticity.Deductions.Invariance

open Filter Homogenization MarkovProcess MeasureTheory PathResults ProbabilityTheory Set Viscous
open scoped BoundedContinuousFunction ENNReal NNReal Topology

variable {d : ℕ}

private theorem tendsto_restart_error {V : ℕ → Vec d → PathLaw d}
    {L : Vec d → PathLaw d} (hL : Continuous L)
    (hV : ∀ n, Continuous (V n))
    (hweak : ∀ x, Tendsto (fun n => V n x) atTop (𝓝 (L x)))
    (x : Vec d) (t : ℝ≥0) (Xi F : ContinuousPath (Vec d) →ᵇ ℝ)
    (hlocal : ∀ K : Set (Vec d), IsCompact K → ∀ a : ℝ, 0 < a →
      ∀ᶠ n in atTop, ∀ y ∈ K,
        ‖(∫ u, F u ∂(V n y).toMeasure) - ∫ u, F u ∂(L y).toMeasure‖ ≤ a) :
    Tendsto (fun n => ∫ w, Xi w * ((∫ u, F u ∂(V n (w t)).toMeasure) -
      ∫ u, F u ∂(L (w t)).toMeasure) ∂(V n x).toMeasure) atTop (𝓝 0) := by
  have he := ContinuousPath.continuous_eval (alpha := Vec d) t
  let m (n : ℕ) := (V n x).map (ContinuousPath.eval t)
  have hlim : Tendsto m atTop (𝓝 ((L x).map (ContinuousPath.eval t))) :=
    ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ (hweak x) he
  have htight := isTightMeasureSet_of_isCompact_closure
    (hlim.isCompact_insert_range.closure_of_subset (subset_insert _ _))
  rw [Metric.tendsto_nhds]
  intro ε hε
  let a := ε / (2 * (‖Xi‖ + 1))
  let b := a / (2 * ‖F‖ + 1)
  have ha : 0 < a := by dsimp [a]; positivity
  have hb : 0 < b := by dsimp [b]; positivity
  obtain ⟨K, hK, htail⟩ := isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mp
    htight (ENNReal.ofReal b) (ENNReal.ofReal_pos.mpr hb)
  filter_upwards [hlocal K hK a ha] with n hn
  have hm : (V n x).toMeasure {w | w t ∉ K} ≤ ENNReal.ofReal b := by
    have hh := htail _ ⟨m n, mem_range_self n, rfl⟩
    rwa [ProbabilityMeasure.toMeasure_map, Measure.map_apply he.measurable hK.measurableSet.compl] at hh
  have htail' : 2 * ‖F‖ * ((V n x).toMeasure {w | w t ∉ K}).toReal ≤ a := by
    calc
      _ ≤ 2 * ‖F‖ * b :=
        mul_le_mul_of_nonneg_left (ENNReal.toReal_le_of_le_ofReal hb.le hm) (by positivity)
      _ ≤ (2 * ‖F‖ + 1) * b := mul_le_mul_of_nonneg_right (by linarith) hb.le
      _ = a := by dsimp [b]; field_simp
  rw [dist_zero_right]
  have hVb : @Measurable _ _ inferInstance (borel (PathLaw d)) (V n) :=
    (hV n).borel_measurable.mono (le_of_eq BorelSpace.measurable_eq.symm) le_rfl
  refine (Markov.limitMarkov_compactError_bound (V n) L hVb hL
    x t Xi F K hK a ha.le hn).trans_lt ?_
  calc
    _ ≤ ‖Xi‖ * (a + a) :=
      mul_le_mul_of_nonneg_left (add_le_add_right htail' a) (norm_nonneg _)
    _ < (‖Xi‖ + 1) * (a + a) :=
      mul_lt_mul_of_pos_right (lt_add_of_pos_right _ zero_lt_one) (add_pos ha ha)
    _ = ε := by dsimp [a]; field_simp; ring

private theorem integral_restart_limit {V : ℕ → Vec d → PathLaw d}
    {L : Vec d → PathLaw d} (hL : Continuous L) (hV : ∀ n, Continuous (V n))
    (hweak : ∀ x, Tendsto (fun n => V n x) atTop (𝓝 (L x)))
    (hMarkov : ∀ n, ∃ K : SubMarkovKernelSemigroup (Vec d), IsStrongMarkovPathFamily (V n) K)
    (x : Vec d) (t : ℝ≥0) (Xi F : ContinuousPath (Vec d) →ᵇ ℝ)
    (hXi : Measurable[ContinuousPath.canonicalFiltration t] Xi)
    (hlocal : ∀ K : Set (Vec d), IsCompact K → ∀ a : ℝ, 0 < a →
      ∀ᶠ n in atTop, ∀ y ∈ K,
        ‖(∫ u, F u ∂(V n y).toMeasure) - ∫ u, F u ∂(L y).toMeasure‖ ≤ a) :
    (∫ w, Xi w * F (ContinuousPath.shift t w) ∂(L x).toMeasure) =
      ∫ w, Xi w * (∫ u, F u ∂(L (w t)).toMeasure) ∂(L x).toMeasure := by
  let X := Xi * F.compContinuous ⟨ContinuousPath.shift t, ContinuousPath.continuous_shift_fixed t⟩
  let U := BoundedContinuousFunction.ofNormedAddCommGroup
    (fun y => ∫ u, F u ∂(L y).toMeasure)
    ((ProbabilityMeasure.continuous_integral_boundedContinuousFunction F).comp hL)
    ‖F‖ (fun y => Markov.norm_pathLaw_integral_le (L y) F)
  let Y := Xi * U.compContinuous ⟨ContinuousPath.eval t, ContinuousPath.continuous_eval t⟩
  have htest (n : ℕ) :
      (∫ w, X w ∂(V n x).toMeasure) - (∫ w, Y w ∂(V n x).toMeasure) =
        ∫ w, Xi w * ((∫ u, F u ∂(V n (w t)).toMeasure) -
          ∫ u, F u ∂(L (w t)).toMeasure) ∂(V n x).toMeasure := by
    obtain ⟨_, hM⟩ := hMarkov n
    have h := Markov.integral_mul_of_deterministic_restart (Markov.selectedPathKernel (V n) hM.1) x t
      (Markov.deterministic_restart_of_isStrongMarkovPathFamily hM x t)
      Xi F hXi Xi.isBounded_range F.continuous.measurable F.isBounded_range
    let W := BoundedContinuousFunction.ofNormedAddCommGroup
      (fun y => ∫ u, F u ∂(V n y).toMeasure)
      ((ProbabilityMeasure.continuous_integral_boundedContinuousFunction F).comp (hV n))
      ‖F‖ (fun y => Markov.norm_pathLaw_integral_le (V n y) F)
    let Z := Xi * W.compContinuous ⟨ContinuousPath.eval t, ContinuousPath.continuous_eval t⟩
    change (∫ w, X w ∂(V n x).toMeasure) = (∫ w, Z w ∂(V n x).toMeasure) at h
    rw [h, ← integral_sub (Z.integrable _) (Y.integrable _)]
    exact integral_congr_ae (ae_of_all _ fun w => (mul_sub (Xi w) _ _).symm)
  have hconv := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp (hweak x)
  have hzero := (tendsto_restart_error hL hV hweak x t Xi F hlocal).congr
    (fun n => (htest n).symm)
  exact sub_eq_zero.mp (tendsto_nhds_unique ((hconv X).sub (hconv Y)) hzero)

private theorem limit_restart (hV : viscousLawsStmt) (hd : 2 ≤ d) {γ : ℝ}
    (hg : 0 < γ ∧ γ ≤ 1 / 32) {P : ProbabilityMeasure (ShellSequence d)}
    {A : Set (ShellSequence d)} {hreg : A ⊆ OmegaReg d γ} {L : A → Family d}
    (hL : IsInviscidLimitFamily P (livePathLawFor hd hg) A hreg L) (j : A) :
    ∀ (t : ℝ≥0) (x : Vec d) (Xi F : ContinuousPath (Vec d) →ᵇ ℝ),
      Measurable[ContinuousPath.canonicalFiltration t] Xi →
      (∫ w, Xi w * F (ContinuousPath.shift t w) ∂(L j x).toMeasure) =
        ∫ w, Xi w * (∫ u, F u ∂(L j (w t)).toMeasure) ∂(L j x).toMeasure := by
  let s : OmegaReg d γ := ⟨j.1, hreg j.2⟩
  let V (n : ℕ) := livePathLawFor hd hg s (viscositySequence n)
  have hcV (n : ℕ) : Continuous (V n) :=
    (hV.1 d hd γ hg s).1.comp (continuous_const.prodMk continuous_id)
  have hc := limit_continuous hV hd hg hL j
  refine fun t x Xi F hXi => integral_restart_limit hc hcV (limit_weak hL j)
    (fun n => ((hV.2 d hd γ hg (viscositySequence n)).2 s).1.1) x t Xi F hXi ?_
  intro K hK a ha
  let : MetricSpace (ContinuousPath (Vec d)) := TopologicalSpace.metrizableSpaceMetric _
  let e := LevyProkhorov.probabilityMeasureHomeomorph (Ω := ContinuousPath (Vec d))
  let E (p : PathLaw d) := ∫ w, F w ∂p.toMeasure
  let B := E ∘ e.symm
  have hB : Continuous B :=
    (ProbabilityMeasure.continuous_integral_boundedContinuousFunction F).comp e.symm.continuous
  have hsK : IsCompact ((e ∘ L j) '' K) := hK.image (e.continuous.comp hc)
  obtain ⟨δ, hδ, hclose⟩ := Metric.mem_uniformity_dist.mp
    (hsK.uniformContinuousAt_of_continuousAt B (fun _ _ => hB.continuousAt)
      (Metric.dist_mem_uniformity ha))
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp (limit_uniform hL j K hK) δ hδ] with n hn y hy
  have hh := hclose (hn y hy) (mem_image_of_mem (e ∘ L j) hy)
  change dist (B (e (L j y))) (B (e (V n y))) < a at hh
  simpa only [B, Function.comp_apply, Homeomorph.symm_apply_apply, E, dist_comm (E (L j y)),
    dist_eq_norm] using hh.le

private theorem limit_starts (hV : viscousLawsStmt) (hd : 2 ≤ d) {γ : ℝ}
    (hg : 0 < γ ∧ γ ≤ 1 / 32) {P : ProbabilityMeasure (ShellSequence d)}
    {A : Set (ShellSequence d)} {hreg : A ⊆ OmegaReg d γ} {L : A → Family d}
    (hL : IsInviscidLimitFamily P (livePathLawFor hd hg) A hreg L) (j : A) (x : Vec d) :
    (L j x).toMeasure {w : ContinuousPath (Vec d) | w 0 = x} = 1 := by
  let C := {w : ContinuousPath (Vec d) | w 0 = x}
  have hC : IsClosed C := isClosed_eq (ContinuousPath.continuous_eval 0) continuous_const
  have hmass (n : ℕ) :
      (livePathLawFor hd hg ⟨j.1, hreg j.2⟩ (viscositySequence n) x).toMeasure C = 1 := by
    obtain ⟨K, hK⟩ := ((hV.2 d hd γ hg (viscositySequence n)).2 ⟨j.1, hreg j.2⟩).1.1
    exact hK.2.2.1 x
  have h := ProbabilityMeasure.limsup_measure_closed_le_of_tendsto (limit_weak hL j x) hC
  simp only [hmass, limsup_const] at h
  exact le_antisymm prob_le_one h

private theorem measurable_endpoint_kernel
    (Q : Kernel (Vec d) (ContinuousPath (Vec d))) [IsMarkovKernel Q] :
    Measurable (fun p : ℝ≥0 × Vec d => Q.map (ContinuousPath.eval p.1) p.2) := by
  apply Measure.measurable_of_measurable_coe
  intro B hB
  have he : Measurable (fun p : (ℝ≥0 × Vec d) × ContinuousPath (Vec d) => p.2 p.1.1) :=
    (continuous_snd.eval continuous_fst.fst).measurable
  let G (p : (ℝ≥0 × Vec d) × ContinuousPath (Vec d)) :=
    ((fun z : (ℝ≥0 × Vec d) × ContinuousPath (Vec d) => z.2 z.1.1) ⁻¹' B).indicator (fun _ => (1 : ℝ≥0∞)) p
  have hG : Measurable G := measurable_const.indicator (he hB)
  convert hG.lintegral_kernel_prod_right' (κ := Q.prodMkLeft ℝ≥0) using 1
  funext p
  rw [Kernel.map_apply' _ (ContinuousPath.continuous_eval p.1).measurable _ hB, Kernel.prodMkLeft_apply]
  exact (lintegral_indicator_one ((ContinuousPath.continuous_eval p.1).measurable hB)).symm

private theorem endpoint_kernel_zero
    (Q : Kernel (Vec d) (ContinuousPath (Vec d))) [IsMarkovKernel Q]
    (hstart : ∀ x, Q x {w : ContinuousPath (Vec d) | w 0 = x} = 1) :
    Q.map (ContinuousPath.eval 0) = Kernel.id := by
  ext x : 1
  rw [Kernel.map_apply _ (ContinuousPath.continuous_eval 0).measurable, Kernel.id_apply]
  have hS : MeasurableSet {w : ContinuousPath (Vec d) | w 0 = x} :=
    (isClosed_eq (ContinuousPath.continuous_eval 0) continuous_const).measurableSet
  have he : ContinuousPath.eval 0 =ᵐ[Q x] fun _ => x :=
    (mem_ae_iff_prob_eq_one hS).mpr (hstart x)
  rw [Measure.map_congr he]
  rw [Measure.map_const, measure_univ, one_smul]

private theorem endpoint_kernel_add
    (Q : Kernel (Vec d) (ContinuousPath (Vec d))) (t s : ℝ≥0)
    (hR : ∀ x, (Q x).map (ContinuousPath.shift t) =
      (Q.comap (ContinuousPath.eval t) (ContinuousPath.continuous_eval t).measurable) ∘ₘ Q x) :
    Q.map (ContinuousPath.eval (t + s)) =
      (Q.map (ContinuousPath.eval s)).comp (Q.map (ContinuousPath.eval t)) := by
  have ht := (ContinuousPath.continuous_eval (alpha := Vec d) t).measurable
  have hs := (ContinuousPath.continuous_eval (alpha := Vec d) s).measurable
  have hts := (ContinuousPath.continuous_eval (alpha := Vec d) (t + s)).measurable
  have hshift := ContinuousPath.measurable_shift_fixed (alpha := Vec d) t
  ext x B hB
  have h := congrArg (fun μ : Measure (ContinuousPath (Vec d)) => μ.map (ContinuousPath.eval s) B)
    (hR x)
  rw [Measure.map_map hs hshift, Measure.map_comp _ _ hs] at h
  have hcomp : ContinuousPath.eval s ∘ ContinuousPath.shift t =
      ContinuousPath.eval (alpha := Vec d) (t + s) :=
    funext fun w => ContinuousPath.shift_apply t s w
  rw [hcomp] at h
  rw [Kernel.map_apply' _ hts _ hB, ← Measure.map_apply hts hB, h,
    Kernel.comp_apply' _ _ _ hB, Kernel.map_apply _ ht, lintegral_map]
  · rw [Measure.bind_apply hB (Kernel.aemeasurable _)]
    congr with w
    rw [Kernel.map_apply' _ hs _ hB, Kernel.map_apply' _ hs _ hB, Kernel.comap_apply]
  · exact (Q.map (ContinuousPath.eval s)).measurable_coe hB
  · exact ht

/-- The locally uniform limit has conservative Markov transition kernels. -/
theorem limit_strongMarkov (hV : viscousLawsStmt) (hd : 2 ≤ d) {gamma : ℝ}
    (hg : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32) {P : ProbabilityMeasure (ShellSequence d)}
    {A : Set (ShellSequence d)} {hreg : A ⊆ OmegaReg d gamma} {L : A → Vec d → PathLaw d}
    (hL : IsInviscidLimitFamily P (livePathLawFor hd hg) A hreg L) (j : A) :
    ∃ K : SubMarkovKernelSemigroup (Vec d), IsStrongMarkovPathFamily (L j) K := by
  have hc := limit_continuous hV hd hg hL j
  have htest := limit_restart hV hd hg hL j
  have hm := Markov.measurable_selected_of_continuous hc
  have hstart := limit_starts hV hd hg hL j
  let Q := Markov.selectedPathKernel (L j) hm
  have hR (x : Vec d) (t : ℝ≥0) (B : Set (ContinuousPath (Vec d)))
      (hB : MeasurableSet[ContinuousPath.canonicalFiltration t] B) :
      ((Q x).restrict B).map (ContinuousPath.shift t) =
        (Q.comap (ContinuousPath.eval t) (ContinuousPath.continuous_eval t).measurable) ∘ₘ
          ((Q x).restrict B) := by
    apply Markov.restart_of_stoppedPath_tests Q x t _ B hB
    intro Xi F
    have hS : Measurable[ContinuousPath.canonicalFiltration t]
        (ContinuousPath.stoppedPath (alpha := Vec d) t) :=
      Measurable.of_comap_le (Markov.markov_stoppedPath_comap t).le
    exact htest t x
      (Xi.compContinuous ⟨ContinuousPath.stoppedPath t, ContinuousPath.continuous_stoppedPath_operator t⟩)
      F (Xi.continuous.measurable.comp hS)
  let : ∀ t : ℝ≥0, IsMarkovKernel (Q.map (ContinuousPath.eval t)) :=
    fun t => Kernel.IsMarkovKernel.map Q (ContinuousPath.continuous_eval t).measurable
  let K : SubMarkovKernelSemigroup (Vec d) :=
    { kernel := fun t => Q.map (ContinuousPath.eval t)
      measurable_kernel := measurable_endpoint_kernel Q
      kernel_zero := endpoint_kernel_zero Q hstart
      kernel_add := fun t s => endpoint_kernel_add Q t s (fun x => by
        simpa only [Measure.restrict_univ] using hR x t univ MeasurableSet.univ)
      isSubMarkovKernel := fun t x => le_of_eq (measure_univ (μ := Q.map (ContinuousPath.eval t) x)) }
  refine ⟨K, hm, fun t x => measure_univ (μ := Q.map (ContinuousPath.eval t) x), hstart, ?_, ?_⟩
  · intro t x
    exact (Kernel.map_apply Q (ContinuousPath.continuous_eval t).measurable x).symm
  · intro x τ hτ B hB
    exact Markov.selected_restart_lt_top (L j) hc hm x (hR x) τ hτ B hB

end SpontaneousStochasticity.Deductions.Invariance
