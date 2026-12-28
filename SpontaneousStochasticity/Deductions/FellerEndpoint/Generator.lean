module

public import SpontaneousStochasticity.Deductions.FellerEndpoint.Occupation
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
import Algsuperdiff.StochasticProcess.Common.DivergenceForm.WholeSpace.ExitMeanValueIdentificationGreen
import SpontaneousStochasticity.Tight.GridSelection
import SpontaneousStochasticity.Modulus.StreamBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import SpontaneousStochasticity.Tight.Event
import SpontaneousStochasticity.Tight.TimeGrid
import Mathlib.Data.Finset.Lattice.Fold
import SpontaneousStochasticity.Scale.Path
import SpontaneousStochasticity.Statements.Defs.IsInviscidLimitFamily
import SpontaneousStochasticity.Closed.EventSupport
import SpontaneousStochasticity.Viscous.Assembly.LawCovariance
import SpontaneousStochasticity.Viscous.Tests.Uniqueness
import SpontaneousStochasticity.Markov.TestError
import SpontaneousStochasticity.Interfaces.Markov
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.Order.Filter.AtTopBot.Archimedean
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
import SpontaneousStochasticity.Viscous.Assembly.PathLawMeasurable
import SpontaneousStochasticity.Invariance.Exhaustion
import SpontaneousStochasticity.Invariance.KilledLaplace
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import SpontaneousStochasticity.LimitSelection.InviscidFamily
import SpontaneousStochasticity.Invariance.KilledPairing
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-! # The uniform generator derivative and the unit discounted resolvent -/

public section

namespace SpontaneousStochasticity.Deductions.FellerEndpoint

open Filter Homogenization MarkovProcess MeasureTheory Set Energyform Invariance MarkovProcess.Semigroup
open scoped BoundedContinuousFunction NNReal Topology ZeroAtInfty ENNReal

noncomputable section

variable {d : ℕ}

private def transition (L : Vec d → PathLaw d) (t : ℝ≥0) (f : Vec d →ᵇ ℝ) (x : Vec d) : ℝ :=
  ∫ w, f (w t) ∂(L x).toMeasure

private theorem transition_bound (L : Vec d → PathLaw d) (t : ℝ≥0)
    (f : Vec d →ᵇ ℝ) (x : Vec d) : ‖transition L t f x‖ ≤ ‖f‖ := by
  exact Markov.norm_pathLaw_integral_le (L x)
    (f.compContinuous ⟨ContinuousPath.eval t, ContinuousPath.continuous_eval t⟩) |>.trans
    (f.norm_compContinuous_le _)

private theorem transition_continuous_time (L : Vec d → PathLaw d)
    (f : Vec d →ᵇ ℝ) (x : Vec d) :
    Continuous (fun t : ℝ => transition L t.toNNReal f x) := by
  unfold transition
  apply continuous_of_dominated (bound := fun _ => ‖f‖)
  · intro t
    exact (f.continuous.comp (ContinuousPath.continuous_eval t.toNNReal)).aestronglyMeasurable
  · intro t
    exact .of_forall fun w => f.norm_coe_le_norm _
  · exact integrable_const _
  · exact .of_forall fun w => f.continuous.comp (w.continuous.comp continuous_real_toNNReal)

private theorem transition_continuous_start (L : Vec d → PathLaw d) (hL : Continuous L)
    (f : Vec d →ᵇ ℝ) (t : ℝ≥0) : Continuous (transition L t f) :=
  (ProbabilityMeasure.continuous_integral_boundedContinuousFunction
    (f.compContinuous ⟨ContinuousPath.eval t, ContinuousPath.continuous_eval t⟩)).comp hL

private theorem right_derivative (L : Vec d → PathLaw d) (hL : Continuous L)
    (hsem : ∀ t s (f : Vec d →ᵇ ℝ) x, transition L (t+s) f x =
      ∫ w, transition L s f (w t) ∂(L x).toMeasure)
    (u v : Vec d →ᵇ ℝ)
    (huv : ∀ ε : ℝ, 0 < ε → ∀ᶠ h : ℝ≥0 in 𝓝[>] 0, ∀ x : Vec d,
      |(h : ℝ)⁻¹ * (transition L h u x - u x) - v x| ≤ ε)
    (x : Vec d) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (fun r : ℝ => transition L r.toNNReal u x)
      (transition L t.toNNReal v x) (Ici t) t := by
  rw [hasDerivWithinAt_iff_tendsto_slope, show Ici t \ {t} = Ioi t by ext r; simp [lt_iff_le_and_ne]]
  have ha : Tendsto (fun r : ℝ => (r - t).toNNReal) (𝓝[>] t) (𝓝[>] (0 : ℝ≥0)) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_, ?_⟩
    · have H : Continuous (fun r : ℝ => (r - t).toNNReal) :=
        continuous_real_toNNReal.comp (continuous_id.sub continuous_const)
      simpa only [sub_self, Real.toNNReal_zero] using (H.tendsto t).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with r hr
      exact Real.toNNReal_pos.mpr (sub_pos.mpr hr)
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [ha.eventually (huv (ε/2) (half_pos hε)), self_mem_nhdsWithin] with r hr hr'
  have hrt : t < r := hr'
  have he : t.toNNReal + (r-t).toNNReal = r.toNNReal := by
    apply NNReal.eq
    rw [NNReal.coe_add, Real.coe_toNNReal _ ht, Real.coe_toNNReal _ (sub_nonneg.mpr hrt.le),
      Real.coe_toNNReal _ (ht.trans hrt.le)]
    ring
  have hi (f : Vec d →ᵇ ℝ) : Integrable (fun w : ContinuousPath (Vec d) => f (w t.toNNReal)) (L x).toMeasure :=
    (f.compContinuous ⟨ContinuousPath.eval t.toNNReal, ContinuousPath.continuous_eval t.toNNReal⟩).integrable _
  have hP : Integrable (fun w : ContinuousPath (Vec d) => transition L (r-t).toNNReal u (w t.toNNReal))
      (L x).toMeasure := Integrable.of_bound
    ((transition_continuous_start L hL u _).comp (ContinuousPath.continuous_eval _)).aestronglyMeasurable
    ‖u‖ (.of_forall fun w => transition_bound L _ u _)
  rw [dist_eq_norm, Real.norm_eq_abs, slope_def_field, div_eq_inv_mul, ← he, hsem]
  change |(r - t)⁻¹ * ((∫ w, transition L (r-t).toNNReal u (w t.toNNReal) ∂(L x).toMeasure) -
    (∫ w, u (w t.toNNReal) ∂(L x).toMeasure)) -
    (∫ w, v (w t.toNNReal) ∂(L x).toMeasure)| < ε
  rw [← integral_sub hP (hi u), ← integral_const_mul]
  have hInt : Integrable (fun w : ContinuousPath (Vec d) =>
      (r-t)⁻¹ * (transition L (r-t).toNNReal u (w t.toNNReal) - u (w t.toNNReal)))
      (L x).toMeasure := (hP.sub (hi u)).const_mul _
  rw [← integral_sub hInt (hi v)]
  have hn := norm_integral_le_of_norm_le
    (integrable_const (μ := (L x).toMeasure) (ε/2))
    (Eventually.of_forall fun w : ContinuousPath (Vec d) => by
      rw [Real.norm_eq_abs]
      simpa only [Real.coe_toNNReal _ (sub_nonneg.mpr hrt.le)] using hr (w t.toNNReal))
  have hhalf : ε / 2 < ε := by linarith
  exact (by simpa only [Real.norm_eq_abs, integral_const, probReal_univ, one_smul] using hn : _ ≤ ε/2).trans_lt hhalf

/-- A uniform derivative of the Markov transition orbit gives the unit Laplace
resolvent identity, without requiring square integrability of the load. -/
theorem generator_unit_resolvent (L : Vec d → PathLaw d) (hL : Continuous L)
    (hstart : ∀ x, (L x).toMeasure {w : ContinuousPath (Vec d) | w 0 = x} = 1)
    (hsem : ∀ t s (f : Vec d →ᵇ ℝ) x,
      (∫ w, f (w (t+s)) ∂(L x).toMeasure) =
        ∫ w, (∫ z, f (z s) ∂(L (w t)).toMeasure) ∂(L x).toMeasure)
    (u v : C₀(Vec d, ℝ))
    (huv : ∀ ε : ℝ, 0 < ε → ∀ᶠ t : ℝ≥0 in 𝓝[>] 0, ∀ x : Vec d,
      |(t : ℝ)⁻¹ * ((∫ w, u (w t) ∂(L x).toMeasure) - u x) - v x| ≤ ε)
    (x : Vec d) :
    energyform_pathLaplace L ⊤ (⟨1, zero_lt_one⟩ : PositiveShift) (u - v).toBCF x = u x := by
  let a := fun t : ℝ => transition L t.toNNReal u.toBCF x
  let b := fun t : ℝ => transition L t.toNNReal v.toBCF x
  let c := fun t : ℝ => Real.exp (-t) * (a t - b t)
  have hc : Continuous c := (Real.continuous_exp.comp continuous_neg).mul
    ((transition_continuous_time L u.toBCF x).sub (transition_continuous_time L v.toBCF x))
  have ha : Continuous a := transition_continuous_time L u.toBCF x
  have ha0 : a 0 = u x := by
    have hmem : ∀ᵐ w ∂(L x).toMeasure, w 0 = x :=
      (mem_ae_iff_prob_eq_one ((isClosed_eq (ContinuousPath.continuous_eval 0) continuous_const).measurableSet)).mpr (hstart x)
    change (∫ w, u (w (Real.toNNReal 0)) ∂(L x).toMeasure) = u x
    rw [Real.toNNReal_zero, integral_congr_ae (hmem.mono fun w hw => congrArg (⇑u) hw), integral_const]
    simp
  have hder (t : ℝ) (ht : 0 ≤ t) :
      HasDerivWithinAt (fun r : ℝ => Real.exp (-r) * a r) (-c t) (Ici t) t := by
    have h := right_derivative L hL hsem u.toBCF v.toBCF huv x ht
    have hE : HasDerivWithinAt (fun r : ℝ => Real.exp (-r)) (-Real.exp (-t)) (Ici t) t := by
      simpa only [Function.comp_def, mul_neg, mul_one] using ((Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_neg t)).hasDerivWithinAt (s := Ici t)
    convert hE.mul h using 1
    unfold c a b
    ring
  have hid (T : ℝ) (hT : 0 ≤ T) :
      Real.exp (-T) * a T = u x - ∫ r in (0 : ℝ)..T, c r := by
    apply eq_of_has_deriv_right_eq (f' := fun t => -c t)
      (a := 0) (b := T) (fun t ht => hder t ht.1) ?_
      ((Real.continuous_exp.comp continuous_neg).mul ha).continuousOn
      (continuous_const.sub ((intervalIntegral.differentiable_integral_of_continuous (a := 0) hc).continuous)).continuousOn ?_ T ⟨hT, le_rfl⟩
    · intro t _
      simpa only [zero_sub] using ((hasDerivAt_const t (u x)).sub
        (intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 t) hc.aestronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt)).hasDerivWithinAt
    · simp [ha0]
  have hi : IntegrableOn c (Ioi (0 : ℝ)) := by
    apply ((exp_neg_integrableOn_Ioi 0 (by norm_num : (0 : ℝ) < 1)).mul_const (‖u.toBCF‖ + ‖v.toBCF‖)).mono' hc.aestronglyMeasurable
    exact .of_forall fun t => by
      simp only [c, norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le, neg_mul, one_mul]
      exact mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans
        (add_le_add (transition_bound L _ _ _) (transition_bound L _ _ _))) (Real.exp_pos _).le
  have hdecay : Tendsto (fun T : ℝ => Real.exp (-T) * a T) atTop (𝓝 0) := by
    apply squeeze_zero_norm (a := fun T => Real.exp (-T) * ‖u.toBCF‖)
    · intro T
      rw [norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le]
      exact mul_le_mul_of_nonneg_left (transition_bound L _ _ _) (Real.exp_pos _).le
    · simpa using Real.tendsto_exp_neg_atTop_nhds_zero.mul_const ‖u.toBCF‖
  have hlim := (intervalIntegral_tendsto_integral_Ioi 0 hi tendsto_id).const_sub (u x)
  have hz : u x - ∫ r in Ioi (0 : ℝ), c r = 0 := tendsto_nhds_unique
    hlim (hdecay.congr' ((eventually_ge_atTop (0 : ℝ)).mono fun T hT => hid T hT))
  rw [energyform_pathLaplace]
  have he (r : ℝ) : c r = Real.exp (-(1 : ℝ) * r) *
      pathTransition L ⊤ r.toNNReal (u-v).toBCF x (integrable_dissipation_path_transition L ⊤ _ _ _) := by
    rw [diss_path_transition_top]
    unfold c a b transition
    have hu : Integrable (fun w : ContinuousPath (Vec d) => u (w r.toNNReal)) (L x).toMeasure :=
      (u.toBCF.compContinuous ⟨ContinuousPath.eval r.toNNReal, ContinuousPath.continuous_eval _⟩).integrable _
    have hv : Integrable (fun w : ContinuousPath (Vec d) => v (w r.toNNReal)) (L x).toMeasure :=
      (v.toBCF.compContinuous ⟨ContinuousPath.eval r.toNNReal, ContinuousPath.continuous_eval _⟩).integrable _
    change Real.exp (-r) * ((∫ w, u (w r.toNNReal) ∂(L x).toMeasure) -
      (∫ w, v (w r.toNNReal) ∂(L x).toMeasure)) =
      Real.exp (-(1 : ℝ) * r) * (∫ w, (u-v) (w r.toNNReal) ∂(L x).toMeasure)
    rw [← integral_sub hu hv, neg_mul, one_mul]
    rfl
  simp_rw [← he]
  exact (sub_eq_zero.mp hz).symm

end

end SpontaneousStochasticity.Deductions.FellerEndpoint
