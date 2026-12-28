module

public import SpontaneousStochasticity.DissipationTheorem.Support
public import SpontaneousStochasticity.Statements.Defs.RescaledTimeLaw
public import Homogenization.Ambient.Euclidean
import SpontaneousStochasticity.Autocorr.Correlation
import Mathlib.MeasureTheory.Integral.Prod

/-! # The two-particle estimate for retained scalar energy -/

public section

namespace SpontaneousStochasticity.DissipationTheorem

open Filter Homogenization MarkovProcess MeasureTheory Set
open scoped ENNReal NNReal

/-- Two independent paths have small separation with probability at most the
uniform closed-ball bound for the rescaled marginal of either path. -/
theorem dissipation_pair_smallBall {d : ℕ} {gamma cstar : ℝ}
    (hg : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32) (hc : 0 < cstar)
    (t : ℝ≥0) (ht : 0 < t) (L : PathLaw d) (r b : ℝ) (hb : 0 ≤ b)
    (hR : 0 < inviscidSpreadingLength hg hc t)
    (hball : ∀ y : Vec d,
      (rescaledTimeLaw hg hc t ht L).toMeasure.real {z | euclideanDist z y ≤ r} ≤ b) :
    let μ := L.toMeasure
    let R := inviscidSpreadingLength hg hc t
    (μ.prod μ).real {w : ContinuousPath (Vec d) × ContinuousPath (Vec d) |
      ‖WithLp.toLp 2 (w.1 t - w.2 t)‖ ≤ R * r} ≤ b := by
  intro μ R
  let eval (w : ContinuousPath (Vec d)) : Vec d := R⁻¹ • w t
  have heval : Continuous eval := by
    unfold eval
    exact (ContinuousPath.continuous_eval (alpha := Vec d) t).const_smul R⁻¹
  have hnorm (x y : Vec d) : euclideanDist x y = ‖WithLp.toLp 2 (x - y)‖ :=
    euclideanNorm_eq_norm_ofVec _
  have hdist : Continuous (fun p : Vec d × Vec d => euclideanDist p.1 p.2) := by
    simp only [hnorm]
    exact (PiLp.continuous_toLp 2 _ |>.comp (continuous_fst.sub continuous_snd)).norm
  let D : Set (ContinuousPath (Vec d) × ContinuousPath (Vec d)) :=
    {w | euclideanDist (eval w.1) (eval w.2) ≤ r}
  have hD : MeasurableSet D :=
    measurableSet_le (hdist.comp ((heval.comp continuous_fst).prodMk
      (heval.comp continuous_snd))).measurable measurable_const
  have heq : D = {w : ContinuousPath (Vec d) × ContinuousPath (Vec d) |
      ‖WithLp.toLp 2 (w.1 t - w.2 t)‖ ≤ R * r} := by
    ext w
    change euclideanDist (R⁻¹ • w.1 t) (R⁻¹ • w.2 t) ≤ r ↔
      ‖WithLp.toLp 2 (w.1 t - w.2 t)‖ ≤ R * r
    rw [euclideanDist_smul, abs_of_nonneg (inv_nonneg.mpr hR.le), hnorm, inv_mul_le_iff₀ hR]
  rw [← heq]
  have hmass (w : ContinuousPath (Vec d)) :
      μ {v | euclideanDist (eval w) (eval v) ≤ r} ≤ ENNReal.ofReal b := by
    have hm : MeasurableSet {z : Vec d | euclideanDist z (eval w) ≤ r} :=
      measurableSet_le ((hdist.comp (continuous_id.prodMk continuous_const)).measurable)
        measurable_const
    have he : μ {v | euclideanDist (eval w) (eval v) ≤ r} =
        (rescaledTimeLaw hg hc t ht L).toMeasure {z | euclideanDist z (eval w) ≤ r} := by
      change μ _ = (μ.map eval) _
      rw [Measure.map_apply heval.measurable hm]
      congr 1
      ext v
      change (euclideanDist (eval w) (eval v) ≤ r) ↔ (euclideanDist (eval v) (eval w) ≤ r)
      rw [euclideanDist_comm (eval w) (eval v)]
    rw [he, ← ENNReal.ofReal_toReal (measure_ne_top _ _)]
    exact ENNReal.ofReal_le_ofReal (hball (eval w))
  have hprod : μ.prod μ D ≤ ENNReal.ofReal b := by
    rw [Measure.prod_apply hD]
    calc
      _ ≤ ∫⁻ _ : ContinuousPath (Vec d), ENNReal.ofReal b ∂μ := lintegral_mono hmass
      _ = ENNReal.ofReal b := by simp
  simpa only [measureReal_def, ENNReal.toReal_ofReal hb] using
    ENNReal.toReal_mono ENNReal.ofReal_ne_top hprod

/-- The quenched pairing is bounded by the initial energy times the small
separation probability of the two independent paths. -/
theorem dissipation_pair_le {d : ℕ} (L : PathLaw d) (t : ℝ≥0) (ell : ℝ)
    (f : Lp ℝ 2 (volume.restrict (univ : Set (Vec d))))
    (hs : ∃ z : Vec d, ∀ᵐ x ∂volume,
      ell < ‖WithLp.toLp 2 (x - z)‖ → f x = 0) :
    let μ := L.toMeasure.prod L.toMeasure
    (∫ w : ContinuousPath (Vec d) × ContinuousPath (Vec d),
        Interfaces.Autocorr.scalarAutocorrelation f (w.1 t - w.2 t) ∂μ) ≤
      μ.real {w : ContinuousPath (Vec d) × ContinuousPath (Vec d) |
        ‖WithLp.toLp 2 (w.1 t - w.2 t)‖ ≤ 2 * ell} * ‖f‖ ^ 2 := by
  intro μ
  let D : Set (ContinuousPath (Vec d) × ContinuousPath (Vec d)) :=
    {w | ‖WithLp.toLp 2 (w.1 t - w.2 t)‖ ≤ 2 * ell}
  have hD : MeasurableSet D := by
    have h := ContinuousPath.continuous_eval (alpha := Vec d) t
    exact measurableSet_le ((PiLp.continuous_toLp 2 _ |>.comp
      ((h.comp continuous_fst).sub (h.comp continuous_snd))).norm.measurable) measurable_const
  let F : ContinuousPath (Vec d) × ContinuousPath (Vec d) → ℝ :=
    fun w => Interfaces.Autocorr.scalarAutocorrelation f (w.1 t - w.2 t)
  change (∫ w, F w ∂μ) ≤ μ.real D * ‖f‖ ^ 2
  have hle (w : ContinuousPath (Vec d) × ContinuousPath (Vec d)) :
      |F w| ≤ D.indicator (fun _ => ‖f‖ ^ 2) w := by
    apply (dissipation_autocorrelation_support ell f hs (w.1 t - w.2 t)).trans_eq
    rfl
  have hb : Integrable (D.indicator (fun _ => ‖f‖ ^ 2)) μ :=
    (integrable_const _).indicator hD
  have htime := (ContinuousPath.continuous_eval (alpha := Vec d) t).measurable
  have hF : Integrable F μ := hb.mono'
    ((Autocorr.measurable_scalarAutocorrelation f).stronglyMeasurable.comp_measurable
      ((htime.comp measurable_fst).sub (htime.comp measurable_snd))).aestronglyMeasurable
    (Eventually.of_forall fun w => by simpa only [Real.norm_eq_abs] using hle w)
  simpa only [integral_indicator_const _ hD, smul_eq_mul] using
    integral_mono hF hb (fun w => (le_abs_self _).trans (hle w))

end SpontaneousStochasticity.DissipationTheorem
