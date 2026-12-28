module

public import SpontaneousStochasticity.Coverage.Stationary.Occupation
public import MarkovProcess.Path.Shift
import SpontaneousStochasticity.Deductions.Variance.Time
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod

/-! # The discounted second moment at a fixed start -/

public section

namespace SpontaneousStochasticity.Deductions.Variance

open Coverage Filter Homogenization MarkovProcess MarkovProcess.Semigroup MeasureTheory Set
open scoped BoundedContinuousFunction NNReal Topology

variable {d : ℕ}

private theorem continuous_occupation (lam : PositiveShift) (f : Vec d →ᵇ ℝ) :
    Continuous (Viscous.occupationIntegral univ lam f) := by
  rw [show Viscous.occupationIntegral univ lam (⇑f) = _ from
    funext (stationaryOccupation_eq lam f)]
  rw [continuous_iff_continuousAt]
  intro w
  apply tendsto_integral_filter_of_dominated_convergence (fun _ => ‖f‖)
  · exact .of_forall fun v => (f.continuous.comp
      (v.continuous.comp continuous_real_toNNReal)).aestronglyMeasurable
  · exact .of_forall fun v => ae_of_all _ fun t => f.norm_coe_le_norm (v t.toNNReal)
  · exact integrable_const _
  · exact ae_of_all _ fun t =>
      (f.continuous.comp (ContinuousPath.continuous_eval t.toNNReal)).continuousAt

private theorem norm_occupation_le (lam : PositiveShift) (f : Vec d →ᵇ ℝ)
    (w : ContinuousPath (Vec d)) :
    ‖Viscous.occupationIntegral univ lam f w‖ ≤ ‖f‖ * (lam : ℝ)⁻¹ := by
  rw [stationaryOccupation_eq, ← discounted_time_real_univ]
  exact norm_integral_le_of_norm_le_const (ae_of_all _ fun t => f.norm_coe_le_norm (w t.toNNReal))

private noncomputable def occupationBCF (lam : PositiveShift) (f : Vec d →ᵇ ℝ) :
    ContinuousPath (Vec d) →ᵇ ℝ :=
  BoundedContinuousFunction.ofNormedAddCommGroup _ (continuous_occupation lam f) _
    (norm_occupation_le lam f)

/-- For a continuous family of path laws, the mean discounted occupation
of a bounded continuous datum is continuous at every start. -/
theorem continuous_occupation_mean {L : Vec d → PathLaw d} (hL : Continuous L)
    (lam : PositiveShift) (f : Vec d →ᵇ ℝ) :
    Continuous (fun x => ∫ w, Viscous.occupationIntegral univ lam f w ∂(L x).toMeasure) :=
  (ProbabilityMeasure.continuous_integral_boundedContinuousFunction (occupationBCF lam f)).comp hL

private theorem occupation_square_triangle (lam : PositiveShift) (f : Vec d →ᵇ ℝ)
    (w : ContinuousPath (Vec d)) :
    (Viscous.occupationIntegral univ lam f w) ^ 2 =
      2 * ∫ s, f (w s.toNNReal) *
        occupationBCF lam f (ContinuousPath.shift s.toNNReal w)
          ∂stationaryTimeMeasure ⟨2 * (lam : ℝ), mul_pos (by norm_num) lam.2⟩ := by
  let a (t : ℝ) := f (w t.toNNReal)
  have ha : Measurable a := f.continuous.measurable.comp
    (w.continuous.measurable.comp measurable_real_toNNReal)
  rw [stationaryOccupation_eq, discounted_square lam ha (fun t => f.norm_coe_le_norm (w t.toNNReal)),
    ← integral_double_discount]
  congr 1
  apply integral_congr_ae
  filter_upwards [discounted_time_ae_pos lam] with s hs
  rw [discounted_upper_integral lam a hs.le]
  have he : (∫ t, a (s + t) ∂stationaryTimeMeasure lam) =
      occupationBCF lam f (ContinuousPath.shift s.toNNReal w) := by
    change _ = Viscous.occupationIntegral univ lam f (ContinuousPath.shift s.toNNReal w)
    rw [stationaryOccupation_eq]
    apply integral_congr_ae
    filter_upwards [discounted_time_ae_pos lam] with t ht
    dsimp only [a]
    rw [ContinuousPath.shift_apply, Real.toNNReal_add_toNNReal hs.le ht.le]
  rw [he]
  ring

/-- Proposition 11.1 at a fixed start. Restart at the earlier time gives the
transition applied to the product of the datum and its mean occupation. -/
theorem second_moment_at_start {L : Vec d → PathLaw d}
    (hRestart : ∀ (t : ℝ≥0) (x : Vec d) (Xi F : ContinuousPath (Vec d) →ᵇ ℝ),
        Measurable[ContinuousPath.canonicalFiltration t] Xi →
        (∫ w, Xi w * F (ContinuousPath.shift t w) ∂(L x).toMeasure) =
          ∫ w, Xi w * (∫ u, F u ∂(L (w t)).toMeasure) ∂(L x).toMeasure)
    (lam : PositiveShift) (f : Vec d →ᵇ ℝ) (x : Vec d) :
    let O := Viscous.occupationIntegral univ lam f
    let u (y : Vec d) := ∫ w, O w ∂(L y).toMeasure
    (∫ w, O w ^ 2 ∂(L x).toMeasure) =
      2 * ∫ s, (∫ w, f (w s.toNNReal) * u (w s.toNNReal) ∂(L x).toMeasure)
        ∂stationaryTimeMeasure ⟨2 * (lam : ℝ), mul_pos (by norm_num) lam.2⟩ := by
  intro O u
  let τ := stationaryTimeMeasure ⟨2 * (lam : ℝ), mul_pos (by norm_num) lam.2⟩
  let F := occupationBCF lam f
  let K (w : ContinuousPath (Vec d)) (s : ℝ) := f (w s.toNNReal) * F (ContinuousPath.shift s.toNNReal w)
  have hK : Measurable (Function.uncurry K) :=
    (f.continuous.measurable.comp stationary_measurable_eval).mul
      (F.continuous.measurable.comp
        (ContinuousPath.continuous_shift.measurable.comp
          ((measurable_real_toNNReal.comp measurable_snd).prodMk measurable_fst)))
  have hi : Integrable (Function.uncurry K) ((L x).toMeasure.prod τ) :=
    Integrable.of_bound hK.aestronglyMeasurable (‖f‖ * ‖F‖) (ae_of_all _ fun p => by
      change ‖f (p.1 p.2.toNNReal) * F (ContinuousPath.shift p.2.toNNReal p.1)‖ ≤ _
      rw [norm_mul]
      exact mul_le_mul (f.norm_coe_le_norm _) (F.norm_coe_le_norm _) (norm_nonneg _) (norm_nonneg _))
  calc
    _ = ∫ w, 2 * ∫ s, K w s ∂τ ∂(L x).toMeasure :=
      integral_congr_ae (ae_of_all _ (occupation_square_triangle lam f))
    _ = 2 * ∫ s, ∫ w, K w s ∂(L x).toMeasure ∂τ := by
      rw [integral_const_mul, integral_integral_swap hi]
    _ = _ := by
      congr 1
      refine integral_congr_ae (ae_of_all _ fun s => ?_)
      let Xi := f.compContinuous ⟨ContinuousPath.eval s.toNNReal, ContinuousPath.continuous_eval _⟩
      exact hRestart s.toNNReal x Xi F
        (f.continuous.measurable.comp (ContinuousPath.measurable_coordinateProcess_canonicalFiltration _))

end SpontaneousStochasticity.Deductions.Variance
