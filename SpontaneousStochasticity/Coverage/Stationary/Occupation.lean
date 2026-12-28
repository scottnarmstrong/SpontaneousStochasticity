module

public import SpontaneousStochasticity.Interfaces.Coverage.Stationary
public import SpontaneousStochasticity.Markov.PathRestart
public import SpontaneousStochasticity.Interfaces.Markov
public import MarkovProcess.Path.Stopping
public import MarkovProcess.Semigroup.Resolvent
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import SpontaneousStochasticity.Scalar.Variance

/-! # Discounted occupation under the Lebesgue mixture of the path laws -/

public section

namespace SpontaneousStochasticity.Coverage

open Filter Homogenization MarkovProcess MarkovProcess.Semigroup MeasureTheory ProbabilityTheory Set
open Interfaces.Invariance
open scoped ENNReal NNReal

variable {d : ℕ}

noncomputable section

/-- The exponentially weighted measure of positive times. -/
@[expose] def stationaryTimeMeasure (lam : PositiveShift) : Measure ℝ :=
  (volume.restrict (Ioi 0)).withDensity (fun t => ENNReal.ofReal (Real.exp (-(lam : ℝ) * t)))

private theorem measurable_stationaryWeight (lam : PositiveShift) :
    Measurable (fun t : ℝ => ENNReal.ofReal (Real.exp (-(lam : ℝ) * t))) := by
  fun_prop

theorem stationaryTime_integral (lam : PositiveShift) (F : ℝ → ℝ) :
    (∫ t, F t ∂stationaryTimeMeasure lam) =
      ∫ t in Ioi (0 : ℝ), Real.exp (-(lam : ℝ) * t) * F t := by
  rw [stationaryTimeMeasure,
    integral_withDensity_eq_integral_toReal_smul (measurable_stationaryWeight lam)
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (Real.exp_pos _).le, smul_eq_mul]

private theorem stationaryTime_integrable_iff (lam : PositiveShift) {F : ℝ → ℝ} :
    Integrable F (stationaryTimeMeasure lam) ↔
      IntegrableOn (fun t => Real.exp (-(lam : ℝ) * t) * F t) (Ici 0) := by
  rw [stationaryTimeMeasure,
    integrable_withDensity_iff_integrable_smul' (measurable_stationaryWeight lam)
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (Real.exp_pos _).le, smul_eq_mul, IntegrableOn,
    restrict_Ioi_eq_restrict_Ici]

instance stationaryTimeMeasure_finite (lam : PositiveShift) :
    IsFiniteMeasure (stationaryTimeMeasure lam) := by
  constructor
  rw [stationaryTimeMeasure, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  exact ((hasFiniteIntegral_iff_ofReal (ae_of_all _ fun t : ℝ =>
    (Real.exp_pos (-(lam : ℝ) * t)).le)).mp
      (exp_neg_integrableOn_Ioi 0 lam.2).hasFiniteIntegral)

private theorem stationaryTime_mass (lam : PositiveShift) :
    (∫ _t : ℝ, (1 : ℝ) ∂stationaryTimeMeasure lam) = (lam : ℝ)⁻¹ := by
  rw [stationaryTime_integral]
  simpa only [mul_one] using
    StronglyContinuousContractionSemigroup.integral_exp_neg_mul_Ioi_zero lam.2

/-- The whole-space occupation formula as integration against positive discounted time. -/
theorem stationaryOccupation_eq (lam : PositiveShift) (f : Vec d → ℝ)
    (w : ContinuousPath (Vec d)) :
    Viscous.occupationIntegral Set.univ lam f w =
      ∫ t, f (w t.toNNReal) ∂stationaryTimeMeasure lam := by
  rw [stationaryTime_integral, Viscous.occupationIntegral, restrict_Ioi_eq_restrict_Ici]
  have hexit : ContinuousPath.exitTime Set.univ w = ⊤ := by
    simp [ContinuousPath.exitTime]
  simp only [hexit, ENNReal.ofReal_lt_top, and_true, Ici]

theorem stationary_measurable_eval :
    Measurable (fun p : ContinuousPath (Vec d) × ℝ => p.1 p.2.toNNReal) :=
  ContinuousEval.continuous_eval.measurable.comp
    (measurable_fst.prodMk (measurable_real_toNNReal.comp measurable_snd))

/-- The state at any fixed time under the Lebesgue mixture has Lebesgue law. -/
theorem stationary_eval_preserving {L : Vec d → PathLaw d} (hL : Measurable L)
    (hInv : hasDissipationLebesgueInvariance L) (t : ℝ≥0) :
    MeasurePreserving (fun z : Vec d × ContinuousPath (Vec d) => z.2 t)
      ((volume : Measure (Vec d)) ⊗ₘ Markov.selectedPathKernel L hL) volume := by
  have he := (ContinuousPath.continuous_eval (alpha := Vec d) t).measurable
  refine ⟨he.comp measurable_snd, ?_⟩
  ext s hs
  have he' : Measurable (fun z : Vec d × ContinuousPath (Vec d) => z.2 t) :=
    he.comp measurable_snd
  rw [Measure.map_apply he' hs]
  let F : Vec d → ℝ≥0∞ := s.indicator 1
  have hF : Measurable F := measurable_const.indicator hs
  rw [← lintegral_indicator_one (he' hs)]
  change (∫⁻ z : Vec d × ContinuousPath (Vec d), F (z.2 t)
    ∂((volume : Measure (Vec d)) ⊗ₘ Markov.selectedPathKernel L hL)) = volume s
  have hF' : Measurable (fun z : Vec d × ContinuousPath (Vec d) => F (z.2 t)) := hF.comp he'
  rw [Measure.lintegral_compProd hF']
  change (∫⁻ x, ∫⁻ w, F (w t) ∂(L x).toMeasure) = volume s
  rw [hInv t F hF, lintegral_indicator_one hs]

private theorem stationary_integral_sq_le {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsFiniteMeasure μ] {a : X → ℝ} (ha : MemLp a 2 μ) :
    (∫ x, a x ∂μ) ^ 2 ≤ (∫ _x, (1 : ℝ) ∂μ) * ∫ x, a x ^ 2 ∂μ := by
  let m := μ.real univ
  let A := ∫ x, a x ∂μ
  let C := ∫ x, a x ^ 2 ∂μ
  have h1 : (∫ _x, (1 : ℝ) ∂μ) = m := by simp [m]
  rw [h1]
  by_cases hμ : μ = 0
  · simp [hμ]
  have hmi : 0 < m := ENNReal.toReal_pos
    (fun h => hμ (Measure.measure_univ_eq_zero.mp h)) (measure_ne_top μ univ)
  have hm := hmi.ne'
  let b := A / m
  have hi := ha.integrable (by norm_num : (1 : ℝ≥0∞) ≤ 2)
  have hc : Integrable (fun _ : X => b ^ 2) μ := integrable_const _
  have hb : Integrable (fun x => (2 * b) * a x) μ := hi.const_mul _
  have hn : 0 ≤ ∫ x, (a x ^ 2 - (2 * b) * a x) + b ^ 2 ∂μ := by
    apply integral_nonneg
    intro x
    change 0 ≤ a x ^ 2 - (2 * b) * a x + b ^ 2
    nlinarith only [sq_nonneg (a x - b)]
  have hs : Integrable (fun x => a x ^ 2 - (2 * b) * a x) μ := ha.integrable_sq.sub hb
  rw [integral_add hs hc,
    integral_sub ha.integrable_sq hb, integral_const_mul, integral_const, smul_eq_mul] at hn
  change 0 ≤ C - (2 * b) * A + m * b ^ 2 at hn
  have he : m * b = A := by dsimp [b]; field_simp
  have he' : m * b ^ 2 = b * A := by rw [← he]; ring
  rw [he'] at hn
  have hle : b * A ≤ C := by linarith only [hn]
  calc
    A ^ 2 = m * (b * A) := by rw [← mul_assoc, he]; ring
    _ ≤ m * C := mul_le_mul_of_nonneg_left hle hmi.le

/-- A square with integrable slices of uniformly bounded mass is integrable
on the product with a finite parameter measure. -/
theorem stationary_integrable_sq_prod {X T : Type*} [MeasurableSpace X] [MeasurableSpace T]
    {μ : Measure X} {τ : Measure T} [SFinite μ] [IsFiniteMeasure τ]
    {G : X × T → ℝ} (hG : Measurable G) {C : ℝ}
    (ht : ∀ t, Integrable (fun x => G (x, t) ^ 2) μ)
    (hnorm : ∀ t, (∫ x, G (x, t) ^ 2 ∂μ) ≤ C) :
    Integrable (fun p => G p ^ 2) (μ.prod τ) := by
  apply (integrable_prod_iff' (hG.pow_const 2).aestronglyMeasurable).mpr
  refine ⟨ae_of_all _ ht, ?_⟩
  have he (t : T) : (∫ x, ‖G (x, t) ^ 2‖ ∂μ) = ∫ x, G (x, t) ^ 2 ∂μ :=
    integral_congr_ae (ae_of_all _ fun x => Real.norm_of_nonneg (sq_nonneg (G (x, t))))
  simp_rw [he]
  refine (integrable_const (μ := τ) C).mono' ((hG.pow_const 2).stronglyMeasurable.integral_prod_left').aestronglyMeasurable (ae_of_all _ fun t => ?_)
  rw [Real.norm_of_nonneg (integral_nonneg (fun x => sq_nonneg (G (x, t))))]
  exact hnorm t

theorem stationary_integral_eval_sq {L : Vec d → PathLaw d} (hL : Measurable L)
    (hInv : hasDissipationLebesgueInvariance L)
    (f : ScalarL2 (Set.univ : Set (Vec d))) (t : ℝ≥0) :
    (∫ z : Vec d × ContinuousPath (Vec d), f (z.2 t) ^ 2
      ∂((volume : Measure (Vec d)) ⊗ₘ Markov.selectedPathKernel L hL)) = ‖f‖ ^ 2 := by
  have hp := stationary_eval_preserving hL hInv t
  have hf := (Lp.stronglyMeasurable f).measurable.pow_const 2
  calc
    _ = ∫ x, f x ^ 2 ∂Measure.map (fun z : Vec d × ContinuousPath (Vec d) => z.2 t)
        ((volume : Measure (Vec d)) ⊗ₘ Markov.selectedPathKernel L hL) :=
      (integral_map hp.measurable.aemeasurable hf.aestronglyMeasurable).symm
    _ = ∫ x, f x ^ 2 := congrArg (fun m => ∫ x, f x ^ 2 ∂m) hp.map_eq
    _ = _ := Scalar.scalar_integral_sq_eq f

theorem stationary_measurable_occupation (lam : PositiveShift)
    {f : Vec d → ℝ} (hf : Measurable f) :
    Measurable (Viscous.occupationIntegral Set.univ lam f) := by
  rw [show Viscous.occupationIntegral Set.univ lam f = _ from
    funext (stationaryOccupation_eq lam f)]
  exact ((hf.comp stationary_measurable_eval).stronglyMeasurable.integral_prod_right'
    (ν := stationaryTimeMeasure lam)).measurable

theorem stationary_occupation_prod_sq {L : Vec d → PathLaw d} (hL : Measurable L)
    (hInv : hasDissipationLebesgueInvariance L) (lam : PositiveShift)
    (f : ScalarL2 (Set.univ : Set (Vec d))) :
    let μ := (volume : Measure (Vec d)) ⊗ₘ Markov.selectedPathKernel L hL
    Integrable (fun p : (Vec d × ContinuousPath (Vec d)) × ℝ => f (p.1.2 p.2.toNNReal) ^ 2)
      (μ.prod (stationaryTimeMeasure lam)) := by
  intro μ
  have hf := (Lp.stronglyMeasurable f).measurable
  have hG : Measurable (fun p : (Vec d × ContinuousPath (Vec d)) × ℝ =>
      f (p.1.2 p.2.toNNReal)) :=
    hf.comp (stationary_measurable_eval.comp (measurable_fst.snd.prodMk measurable_snd))
  have hsq : Integrable (fun x => f x ^ 2) (volume : Measure (Vec d)) := by
    simpa only [Measure.restrict_univ] using (Lp.memLp f).integrable_sq
  exact stationary_integrable_sq_prod hG
    (fun t => (stationary_eval_preserving hL hInv t.toNNReal).integrable_comp_of_integrable hsq)
    (fun t => (stationary_integral_eval_sq hL hInv f t.toNNReal).le)

/-- The basic occupation bound as an integral on the joint start and path space. -/
theorem stationary_occupation_bound {L : Vec d → PathLaw d} (hL : Measurable L)
    (hInv : hasDissipationLebesgueInvariance L) (lam : PositiveShift)
    (f : ScalarL2 (Set.univ : Set (Vec d))) :
    let Q := Markov.selectedPathKernel L hL
    let μ := (volume : Measure (Vec d)) ⊗ₘ Q
    let O := Viscous.occupationIntegral Set.univ lam (⇑f)
    (∀ᵐ z ∂μ, IntegrableOn (fun t : ℝ => Real.exp (-(lam : ℝ) * t) *
      f (z.2 t.toNNReal)) (Ici 0)) ∧
    Integrable (fun z => (O z.2) ^ 2) μ ∧
    (∫ z, (O z.2) ^ 2 ∂μ) ≤ (lam : ℝ)⁻¹ ^ 2 * ‖f‖ ^ 2 := by
  intro Q μ O
  let τ := stationaryTimeMeasure lam
  let G (z : Vec d × ContinuousPath (Vec d)) (t : ℝ) := f (z.2 t.toNNReal)
  have hf := (Lp.stronglyMeasurable f).measurable
  have hQ : Integrable (fun p : (Vec d × ContinuousPath (Vec d)) × ℝ => G p.1 p.2 ^ 2)
      (μ.prod τ) := stationary_occupation_prod_sq hL hInv lam f
  have hGmem : ∀ᵐ z ∂μ, MemLp (G z) 2 τ := by
    filter_upwards [hQ.prod_right_ae] with z hz
    have hm : Measurable (G z) :=
      hf.comp (z.2.continuous.measurable.comp measurable_real_toNNReal)
    exact (memLp_two_iff_integrable_sq hm.aestronglyMeasurable).mpr hz
  have hO : Measurable O := stationary_measurable_occupation lam hf
  let J := fun z => ∫ t, G z t ^ 2 ∂τ
  have hJ : Integrable J μ := hQ.integral_prod_left
  have hle : ∀ᵐ z ∂μ, (O z.2) ^ 2 ≤ (lam : ℝ)⁻¹ * J z := by
    filter_upwards [hGmem] with z hz
    have h := stationary_integral_sq_le hz
    rw [stationaryTime_mass] at h
    simpa only [O, stationaryOccupation_eq] using h
  have hOi : Integrable (fun z => (O z.2) ^ 2) μ :=
    (hJ.const_mul _).mono' ((hO.comp measurable_snd).pow_const 2).aestronglyMeasurable
      (hle.mono fun z hz => by rwa [Real.norm_of_nonneg (sq_nonneg _)])
  refine ⟨hGmem.mono fun z hz => (stationaryTime_integrable_iff lam).mp
    (hz.integrable (by norm_num : (1 : ℝ≥0∞) ≤ 2)), hOi, ?_⟩
  calc
    _ ≤ ∫ z, (lam : ℝ)⁻¹ * J z ∂μ := integral_mono_ae hOi (hJ.const_mul _) hle
    _ = (lam : ℝ)⁻¹ * (∫ t, ∫ z, G z t ^ 2 ∂μ ∂τ) := by
      rw [integral_const_mul, integral_integral_swap hQ]
    _ = (lam : ℝ)⁻¹ ^ 2 * ‖f‖ ^ 2 := by
      have hnorm (t : ℝ) : (∫ z, G z t ^ 2 ∂μ) = ‖f‖ ^ 2 :=
        stationary_integral_eval_sq hL hInv f t.toNNReal
      simp_rw [hnorm]
      have hm := stationaryTime_mass lam
      rw [integral_const, smul_eq_mul, mul_one] at hm
      change (lam : ℝ)⁻¹ * (∫ _t : ℝ, ‖f‖ ^ 2 ∂stationaryTimeMeasure lam) = _
      rw [integral_const, smul_eq_mul, hm]
      ring

end

end SpontaneousStochasticity.Coverage
