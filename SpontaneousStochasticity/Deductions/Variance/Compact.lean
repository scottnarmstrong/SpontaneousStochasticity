module

public import SpontaneousStochasticity.Deductions.Variance.Path
public import SpontaneousStochasticity.Coverage.Stationary.Mean
import SpontaneousStochasticity.Deductions.Variance.Time
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Kernel.Composition.IntegralCompProd

/-! # The spatially integrated second moment for compact data -/

public section

namespace SpontaneousStochasticity.Deductions.Variance

open Coverage Filter Homogenization MarkovProcess MarkovProcess.Semigroup MeasureTheory ProbabilityTheory Set
open Interfaces.Invariance
open scoped BoundedContinuousFunction ENNReal NNReal

variable {d : ℕ}

private theorem integral_state_eval {L : Vec d → PathLaw d} (hL : Measurable L)
    (hInv : hasDissipationLebesgueInvariance L) (t : ℝ≥0)
    {g : Vec d → ℝ} (hg : Measurable g) (hi : Integrable g volume) :
    (∫ z : Vec d × ContinuousPath (Vec d), g (z.2 t)
      ∂((volume : Measure (Vec d)) ⊗ₘ Markov.selectedPathKernel L hL)) = ∫ y, g y := by
  let μ := (volume : Measure (Vec d)) ⊗ₘ Markov.selectedPathKernel L hL
  let e (z : Vec d × ContinuousPath (Vec d)) := z.2 t
  have hp := stationary_eval_preserving hL hInv t
  have hpart (a : Vec d → ℝ≥0∞) (ha : Measurable a) :
      (∫⁻ z, a (e z) ∂μ) = ∫⁻ y, a y := by
    have hae : Measurable (fun z : Vec d × ContinuousPath (Vec d) => a (z.2 t)) :=
      ha.comp hp.measurable
    change (∫⁻ z : Vec d × ContinuousPath (Vec d), a (z.2 t)
      ∂((volume : Measure (Vec d)) ⊗ₘ Markov.selectedPathKernel L hL)) = _
    rw [Measure.lintegral_compProd hae]
    exact hInv t a ha
  have hie : Integrable (fun z => g (e z)) μ := hp.integrable_comp_of_integrable hi
  change (∫ z, g (e z) ∂μ) = _
  rw [integral_eq_lintegral_pos_part_sub_lintegral_neg_part hie,
    integral_eq_lintegral_pos_part_sub_lintegral_neg_part hi]
  have hpos := hpart (fun y => ENNReal.ofReal (g y)) hg.ennreal_ofReal
  have hneg := hpart (fun y => ENNReal.ofReal (-g y)) hg.neg.ennreal_ofReal
  rw [show (∫⁻ z, ENNReal.ofReal (g (e z)) ∂μ) = _ from hpos,
    show (∫⁻ z, ENNReal.ofReal (-g (e z)) ∂μ) = _ from hneg]

private theorem integral_transition_time {L : Vec d → PathLaw d} (hL : Measurable L)
    (hInv : hasDissipationLebesgueInvariance L) (lam : PositiveShift)
    (g : Vec d →ᵇ ℝ) (hg : Integrable g volume) :
    (∫ x, ∫ t, (∫ w, g (w t.toNNReal) ∂(L x).toMeasure) ∂stationaryTimeMeasure lam) =
      (lam : ℝ)⁻¹ * ∫ y, g y := by
  let μ := (volume : Measure (Vec d)) ⊗ₘ Markov.selectedPathKernel L hL
  let τ := stationaryTimeMeasure lam
  let K (w : ContinuousPath (Vec d)) (t : ℝ) := g (w t.toNNReal)
  have hK : Measurable (Function.uncurry K) := g.continuous.measurable.comp stationary_measurable_eval
  have hJ : Integrable (fun p : (Vec d × ContinuousPath (Vec d)) × ℝ => K p.1.2 p.2)
      (μ.prod τ) := by
    apply (integrable_prod_iff' (hK.comp (measurable_fst.snd.prodMk measurable_snd)).aestronglyMeasurable).mpr
    refine ⟨ae_of_all _ fun t => (stationary_eval_preserving hL hInv t.toNNReal).integrable_comp_of_integrable hg, ?_⟩
    change Integrable (fun t => ∫ z, ‖K z.2 t‖ ∂μ) τ
    have he (t : ℝ) : (∫ z, ‖K z.2 t‖ ∂μ) = ∫ y, ‖g y‖ :=
      integral_state_eval hL hInv t.toNNReal g.continuous.measurable.norm hg.norm
    simp_rw [he]
    exact integrable_const _
  have hs (x : Vec d) : Integrable (Function.uncurry K) ((L x).toMeasure.prod τ) :=
    Integrable.of_bound hK.aestronglyMeasurable ‖g‖ (ae_of_all _ fun p => g.norm_coe_le_norm _)
  have hswap : Integrable
      (Function.uncurry (fun (z : Vec d × ContinuousPath (Vec d)) t => K z.2 t)) (μ.prod τ) :=
    hJ
  calc
    _ = ∫ x, ∫ w, (∫ t, K w t ∂τ) ∂(L x).toMeasure := by
      exact integral_congr_ae (ae_of_all _ fun x => (integral_integral_swap (hs x)).symm)
    _ = ∫ z, ∫ t, K z.2 t ∂τ ∂μ := (Measure.integral_compProd hJ.integral_prod_left).symm
    _ = ∫ t, ∫ z, K z.2 t ∂μ ∂τ := integral_integral_swap hswap
    _ = ∫ _t, (∫ y, g y) ∂τ := by
      exact integral_congr_ae (ae_of_all _ fun t =>
        integral_state_eval hL hInv t.toNNReal g.continuous.measurable hg)
    _ = _ := by
      rw [integral_const, smul_eq_mul, discounted_time_real_univ]

/-- Proposition 11.1 for compactly supported continuous data. Lebesgue
invariance integrates the transition of the datum times the mean occupation. -/
theorem integrated_second_moment_compact {L : Vec d → PathLaw d} (hL : Continuous L)
    (hm : Measurable L) (hInv : hasDissipationLebesgueInvariance L)
    (hRestart : ∀ (t : ℝ≥0) (x : Vec d) (Xi F : ContinuousPath (Vec d) →ᵇ ℝ),
        Measurable[ContinuousPath.canonicalFiltration t] Xi →
        (∫ w, Xi w * F (ContinuousPath.shift t w) ∂(L x).toMeasure) =
          ∫ w, Xi w * (∫ u, F u ∂(L (w t)).toMeasure) ∂(L x).toMeasure)
    (lam : PositiveShift) (f : Vec d →ᵇ ℝ) (hf : HasCompactSupport f) :
    let O := Viscous.occupationIntegral univ lam f
    let u (x : Vec d) := ∫ w, O w ∂(L x).toMeasure
    (∫ x, ∫ w, O w ^ 2 ∂(L x).toMeasure) = (lam : ℝ)⁻¹ * ∫ x, f x * u x := by
  intro O u
  let τ := stationaryTimeMeasure ⟨2 * (lam : ℝ), mul_pos (by norm_num) lam.2⟩
  have hg : Continuous (fun x => f x * u x) := f.continuous.mul (continuous_occupation_mean hL lam f)
  have hk : HasCompactSupport (fun x => f x * u x) := hf.mul_right (f' := u)
  let g := (⟨⟨_, hg⟩, hk⟩ : CompactlySupportedContinuousMap (Vec d) ℝ).toBoundedContinuousFunction
  have hi : Integrable g volume := hg.integrable_of_hasCompactSupport hk
  calc
    _ = ∫ x, 2 * ∫ s, (∫ w, g (w s.toNNReal) ∂(L x).toMeasure) ∂τ :=
      integral_congr_ae (ae_of_all _ fun x => second_moment_at_start hRestart lam f x)
    _ = 2 * ((2 * (lam : ℝ))⁻¹ * ∫ y, g y) := by
      rw [integral_const_mul, integral_transition_time hm hInv _ g hi]
    _ = _ := by
      change 2 * ((2 * (lam : ℝ))⁻¹ * ∫ y, g y) = (lam : ℝ)⁻¹ * ∫ y, g y
      field_simp [lam.2.ne']

end SpontaneousStochasticity.Deductions.Variance
