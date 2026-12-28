module

public import SpontaneousStochasticity.Statements.Defs.OpenCube
public import Algsuperdiff.StochasticProcess.Common.DivergenceForm.BoundedMeasurableResolvent
public import Mathlib.Topology.ContinuousMap.Bounded.Normed
public import MarkovProcess.Killed.Resolvent
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Typeclasses.NullSingletonClass
import SpontaneousStochasticity.FractionalNecas.OpenCube

/-!
# Real occupation integrals up to the exit time

The zero extension and the survival set implement the bounded cube test.
Finite mean lifetime gives real integrability at every nonnegative shift.
-/

public section

namespace SpontaneousStochasticity.Viscous

open DivergenceFormProcess.Form Homogenization MarkovProcess MeasureTheory Set
open MarkovProcess.SubMarkovKernelSemigroup
open scoped ENNReal NNReal BoundedContinuousFunction

noncomputable section

variable {d : ℕ}

/-- The bounded continuous cube datum, extended by zero to the ambient space. -/
abbrev extendCubeDatum (Q : Set (Vec d)) (f : Q →ᵇ ℝ) : Vec d → ℝ :=
  domainExtension f

theorem extendCubeDatum_apply (Q : Set (Vec d)) (f : Q →ᵇ ℝ) (x : Vec d) :
    extendCubeDatum Q f x = (by classical exact if hx : x ∈ Q then f ⟨x, hx⟩ else 0) := by
  classical
  by_cases hx : x ∈ Q
  · rw [dite_eq_left hx]
    exact domainExtension_of_mem hx
  · rw [dite_eq_right hx]
    apply Function.extend_apply' f (0 : Vec d → ℝ) x
    rintro ⟨y, rfl⟩
    exact hx y.property

theorem measurable_extendCubeDatum (z : Vec d) (r : ℝ) (f : openCube z r →ᵇ ℝ) :
    Measurable (extendCubeDatum (openCube z r) f) := by
  refine measurable_domainExtension (?_ : MeasurableSet (openCube z r)) f.continuous.measurable
  rw [FractionalNecas.necas_cube_eq_axisCube]
  exact (isOpen_axisCube _ _).measurableSet

theorem abs_extendCubeDatum_le_norm (z : Vec d) (r : ℝ) (f : openCube z r →ᵇ ℝ) (x : Vec d) :
    |extendCubeDatum (openCube z r) f x| ≤ ‖f‖ := by
  simpa only [abs_of_nonneg (norm_nonneg f)] using abs_domainExtension_le f.norm_coe_le_norm x

/-- Discounted real occupation up to the first exit, with strict survival. -/
@[expose] def occupationIntegral {E : Type*} [TopologicalSpace E]
    (Q : Set E) (lam : ℝ) (F : E → ℝ) (w : ContinuousPath E) : ℝ :=
  ∫ t in {t : ℝ | 0 ≤ t ∧ ENNReal.ofReal t < ContinuousPath.exitTime Q w},
    Real.exp (-lam * t) * F (w (Real.toNNReal t))

/-- The real occupation variable used in the cube characterization. -/
abbrev cubeOccupation (Q : Set (Vec d)) (lam : ℝ) (f : Q →ᵇ ℝ)
    (w : ContinuousPath (Vec d)) : ℝ :=
  occupationIntegral Q lam (extendCubeDatum Q f) w

section Occupation

variable {E : Type*} [MetricSpace E] [MeasurableSpace E] [BorelSpace E]

variable {Q : Set E} {lam : ℝ} {F : E → ℝ}

private theorem volume_occupationTimes (τ : ℝ≥0∞) :
    volume {t : ℝ | 0 ≤ t ∧ ENNReal.ofReal t < τ} = τ := by
  let S := {t : ℝ | ENNReal.ofReal t < τ}
  have hS : MeasurableSet S := measurableSet_lt ENNReal.measurable_ofReal measurable_const
  have heq : {t : ℝ | 0 ≤ t ∧ ENNReal.ofReal t < τ} = S ∩ Ici 0 := by
    ext t
    exact and_comm
  rw [heq, ← Measure.restrict_apply hS, ← restrict_Ioi_eq_restrict_Ici,
    Measure.restrict_apply hS]
  change volume ({t : ℝ | ((Real.toNNReal t : NNReal) : ℝ≥0∞) < τ} ∩ Ioi 0) = τ
  rw [ContinuousPath.survivalSet]
  by_cases ht : τ = ⊤
  · rw [ite_eq_left ht, ht, Real.volume_Ioi]
  · rw [ite_eq_right ht, Real.volume_Ioo, sub_zero, ENNReal.ofReal_toReal ht]

omit [MeasurableSpace E] [BorelSpace E] in
private theorem occupationIntegrand_bound (hlam : 0 ≤ lam) {D : ℝ}
    (hFD : ∀ x, |F x| ≤ D) (w : ContinuousPath E) {t : ℝ} (ht : 0 ≤ t) :
    ‖Real.exp (-lam * t) * F (w (Real.toNNReal t))‖ ≤ D := by
  have he : Real.exp (-lam * t) ≤ 1 :=
    Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hlam) ht)
  rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Real.exp_pos _).le]
  exact (mul_le_mul_of_nonneg_right he (abs_nonneg _)).trans (by simpa only [one_mul] using hFD _)

private theorem measurable_occupationIntegrand (lam : ℝ) (hF : Measurable F) :
    Measurable (fun p : ContinuousPath E × ℝ =>
      Real.exp (-lam * p.2) * F (p.1 (Real.toNNReal p.2))) := by
  have heval : Measurable (fun p : ContinuousPath E × ℝ => p.1 (Real.toNNReal p.2)) :=
    ContinuousEval.continuous_eval.measurable.comp
      (measurable_fst.prodMk (measurable_real_toNNReal.comp measurable_snd))
  exact ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).measurable.comp
    measurable_snd).mul (hF.comp heval)

private theorem measurable_occupationIntegral (hQ : IsOpen Q) (hF : Measurable F) :
    Measurable (occupationIntegral Q lam F) := by
  let S := {p : ContinuousPath E × ℝ | 0 ≤ p.2 ∧
    ENNReal.ofReal p.2 < ContinuousPath.exitTime Q p.1}
  have hS : MeasurableSet S :=
    (measurableSet_le measurable_const measurable_snd).inter
      (measurableSet_lt (ENNReal.measurable_ofReal.comp measurable_snd)
        ((ContinuousPath.measurable_exitTime Q hQ).comp measurable_fst))
  have hs := ((measurable_occupationIntegrand lam hF).indicator hS).stronglyMeasurable
    |>.integral_prod_right' (ν := volume)
  have heq : occupationIntegral Q lam F = fun w => ∫ t : ℝ,
      S.indicator (fun p => Real.exp (-lam * p.2) * F (p.1 (Real.toNNReal p.2))) (w, t) := by
    funext w
    have hw : MeasurableSet {t : ℝ | 0 ≤ t ∧ ENNReal.ofReal t < ContinuousPath.exitTime Q w} :=
      measurable_prodMk_left hS
    rw [occupationIntegral, ← integral_indicator hw]
    rfl
  rw [heq]
  exact hs.measurable

private theorem integrableOn_occupationIntegrand (hlam : 0 ≤ lam) (hF : Measurable F)
    {D : ℝ} (hFD : ∀ x, |F x| ≤ D) {w : ContinuousPath E}
    (hw : ContinuousPath.exitTime Q w ≠ ⊤) :
    IntegrableOn (fun t : ℝ => Real.exp (-lam * t) * F (w (Real.toNNReal t)))
      {t : ℝ | 0 ≤ t ∧ ENNReal.ofReal t < ContinuousPath.exitTime Q w} := by
  let S := {t : ℝ | 0 ≤ t ∧ ENNReal.ofReal t < ContinuousPath.exitTime Q w}
  have hS : MeasurableSet S := measurableSet_Ici.inter
    (measurableSet_lt ENNReal.measurable_ofReal measurable_const)
  refine IntegrableOn.of_bound (C := D) ?_ ?_ (ae_restrict_of_forall_mem hS ?_)
  · rwa [volume_occupationTimes, lt_top_iff_ne_top]
  · exact ((measurable_occupationIntegrand lam hF).comp
      (measurable_const.prodMk measurable_id)).aestronglyMeasurable
  · exact fun t ht => occupationIntegrand_bound hlam hFD w ht.1

theorem integrable_occupationIntegral (hQ : IsOpen Q) (hlam : 0 ≤ lam) (hF : Measurable F)
    {D : ℝ} (hFD : ∀ x, |F x| ≤ D) {μ : Measure (ContinuousPath E)}
    (hmean : (∫⁻ w, ContinuousPath.exitTime Q w ∂μ) < ⊤) :
    Integrable (occupationIntegral Q lam F) μ := by
  have ht := (ContinuousPath.measurable_exitTime Q hQ).aemeasurable (μ := μ)
  refine ((integrable_toReal_of_lintegral_ne_top ht hmean.ne).const_mul D).mono'
    (measurable_occupationIntegral hQ hF).aestronglyMeasurable ?_
  filter_upwards [ae_lt_top' ht hmean.ne] with w hw
  let S := {t : ℝ | 0 ≤ t ∧ ENNReal.ofReal t < ContinuousPath.exitTime Q w}
  have hvol : volume S = ContinuousPath.exitTime Q w := volume_occupationTimes _
  have hnorm := norm_setIntegral_le_of_norm_le_const (s := S)
    (f := fun t => Real.exp (-lam * t) * F (w (Real.toNNReal t)))
    (hvol ▸ hw) (fun t ht => occupationIntegrand_bound hlam hFD w ht.1)
  simpa only [occupationIntegral, Measure.real, hvol] using hnorm

theorem ae_occupationIntegral_sub (hlam : 0 ≤ lam) {F G : E → ℝ}
    (hF : Measurable F) (hG : Measurable G)
    {D B : ℝ} (hFD : ∀ x, |F x| ≤ D) (hGB : ∀ x, |G x| ≤ B)
    {μ : Measure (ContinuousPath E)} (hQ : IsOpen Q)
    (hmean : (∫⁻ w, ContinuousPath.exitTime Q w ∂μ) < ⊤) :
    occupationIntegral Q lam (fun x => F x - G x) =ᵐ[μ]
      fun w => occupationIntegral Q lam F w - occupationIntegral Q lam G w := by
  filter_upwards [ae_lt_top (ContinuousPath.measurable_exitTime Q hQ) hmean.ne]
    with w hw
  simp only [occupationIntegral, mul_sub]
  exact integral_sub (integrableOn_occupationIntegrand hlam hF hFD hw.ne)
    (integrableOn_occupationIntegrand hlam hG hGB hw.ne)

variable [CompleteSpace E] [SecondCountableTopology E] [Nonempty E]

/-- At every nonnegative shift, the real integral gives the extended killed
resolvent for a nonnegative bounded load when the mean exit is finite. -/
theorem ofReal_integral_occupationIntegral (P : SubMarkovKernelSemigroup E)
    (hP : P.IsConservative) (hQ : IsOpen Q) (hlam : 0 ≤ lam)
    (hF : Measurable F) (hF0 : ∀ x, 0 ≤ F x) {D : ℝ} (hFD : ∀ x, |F x| ≤ D) (x : E)
    (hmean : (∫⁻ w, ContinuousPath.exitTime Q w
      ∂(IsConservative.continuousProcess P hP x)) < ⊤) :
    ENNReal.ofReal (∫ w, occupationIntegral Q lam F w ∂(IsConservative.continuousProcess P hP x)) =
      IsConservative.killedResolvent P hP Q hQ lam (fun y => ENNReal.ofReal (F y)) x := by
  let μ := IsConservative.continuousProcess P hP x
  have hnonneg : ∀ w, 0 ≤ occupationIntegral Q lam F w := fun w =>
    integral_nonneg (fun t => mul_nonneg (Real.exp_pos _).le (hF0 _))
  rw [ofReal_integral_eq_lintegral_ofReal (integrable_occupationIntegral hQ hlam hF hFD hmean)
    (Filter.Eventually.of_forall hnonneg)]
  rw [IsConservative.killedResolvent_eq_lintegral P hP Q hQ lam
    (f := fun y => ENNReal.ofReal (F y)) (ENNReal.measurable_ofReal.comp hF) x]
  refine lintegral_congr_ae ?_
  filter_upwards [ae_lt_top (μ := μ)
    (ContinuousPath.measurable_exitTime Q hQ) hmean.ne] with w hw
  rw [occupationIntegral, ofReal_integral_eq_lintegral_ofReal
    (integrableOn_occupationIntegrand hlam hF hFD hw.ne)
    (Filter.Eventually.of_forall fun t => mul_nonneg (Real.exp_pos _).le (hF0 _))]
  let S := {t : ℝ | ((Real.toNNReal t : NNReal) : ℝ≥0∞) < ContinuousPath.exitTime Q w}
  have hS : MeasurableSet S := measurableSet_lt ENNReal.measurable_ofReal measurable_const
  have heq : {t : ℝ | 0 ≤ t ∧ ENNReal.ofReal t < ContinuousPath.exitTime Q w} = S ∩ Ici 0 := by
    ext t
    exact and_comm
  rw [heq, ← Measure.restrict_restrict hS, ← restrict_Ioi_eq_restrict_Ici,
    ← lintegral_indicator hS]
  apply lintegral_congr
  intro t
  by_cases ht : t ∈ S
  · rw [indicator_of_mem ht]
    change ENNReal.ofReal _ = _ * S.indicator _ t
    rw [indicator_of_mem ht, ENNReal.ofReal_mul (Real.exp_pos _).le]
  · rw [indicator_of_notMem ht]
    change 0 = _ * S.indicator _ t
    rw [indicator_of_notMem ht, mul_zero]

end Occupation

end

end SpontaneousStochasticity.Viscous
