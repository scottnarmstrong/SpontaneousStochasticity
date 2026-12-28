module

public import SpontaneousStochasticity.PathResults.Interfaces.SelectionData
import MarkovProcess.Trajectory.ExpectedExitTime

/-! # Continuity and bounds for discounted tests up to a truncated exit -/

public section

namespace SpontaneousStochasticity.PathResults.StoppedLimit

open Filter Homogenization MarkovProcess MeasureTheory ProbabilityTheory Set TopologicalSpace
open scoped BoundedContinuousFunction NNReal ENNReal Distributions Topology

noncomputable section

variable {d : ℕ}

local notation "Path" => ContinuousPath (Vec d)

variable {Q : Opens (Vec d)} {a : ℝ} {u f : C(Vec d, ℝ)}

private def value (a : ℝ) (u f : C(Vec d, ℝ)) (p : Path × ℝ≥0) : ℝ :=
  Real.exp (-a * (p.2 : ℝ)) * u (p.1 p.2) +
    ∫ r in (0 : ℝ)..(p.2 : ℝ), Real.exp (-a * r) * f (p.1 r.toNNReal)

private theorem continuous_value : Continuous (value a u f) := by
  apply Continuous.add
  · exact (continuous_const.mul (NNReal.continuous_coe.comp continuous_snd)).rexp.mul
      (u.continuous.comp continuous_eval)
  · let g (p : Path × ℝ≥0) (r : ℝ) := Real.exp (-a * r) * f (p.1 r.toNNReal)
    have hg : Continuous g.uncurry :=
      (continuous_const.mul continuous_snd).rexp.mul (f.continuous.comp (continuous_eval.comp
        ((continuous_fst.comp continuous_fst).prodMk (continuous_real_toNNReal.comp continuous_snd))))
    exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous hg
      (NNReal.continuous_coe.comp continuous_snd)

/-- A finite time horizon gives a bound independent of the exit domain. -/
theorem process_bound (Q : Opens (Vec d)) (ha : 0 < a) {b c : ℝ}
    (hu : ∀ y, ‖u y‖ ≤ b) (hf : ∀ y, ‖f y‖ ≤ c)
    (t : ℝ≥0) (w : Path) :
    ‖stoppedPotentialProcess Q a u f t w‖ ≤ b + c * t := by
  have he (r : ℝ) (hr : 0 ≤ r) : ‖Real.exp (-a * r)‖ ≤ 1 := by
    rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff]
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ha.le) hr
  let T := ContinuousPath.exitTimeTrunc Q t w
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (he T T.2)).trans (hu _)
  · have h (r : ℝ) (hr : r ∈ uIoc 0 (T : ℝ)) :
        ‖Real.exp (-a * r) * f (w r.toNNReal)‖ ≤ c := by
      rw [uIoc_of_le (show (0 : ℝ) ≤ T from T.2)] at hr
      rw [norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) (he r hr.1.le)).trans (hf _)
    refine (intervalIntegral.norm_integral_le_of_norm_le_const h).trans ?_
    rw [sub_zero, abs_of_nonneg (show (0 : ℝ) ≤ T from T.2)]
    exact mul_le_mul_of_nonneg_left (NNReal.coe_le_coe.mpr (ContinuousPath.exitTimeTrunc_le _ _ _))
      ((norm_nonneg _).trans (hf 0))

/-- Uniform errors in the potential do not increase upon stopping. -/
theorem process_sub_bound (Q : Opens (Vec d)) (ha : 0 < a) {v : C(Vec d, ℝ)}
    (f : C(Vec d, ℝ)) {ε : ℝ} (h : ∀ y, ‖u y - v y‖ ≤ ε) (t : ℝ≥0) (w : Path) :
    ‖stoppedPotentialProcess Q a u f t w - stoppedPotentialProcess Q a v f t w‖ ≤ ε := by
  simp only [stoppedPotentialProcess, add_sub_add_right_eq_sub, ← mul_sub, norm_mul,
    Real.norm_of_nonneg (Real.exp_pos _).le]
  exact (mul_le_of_le_one_left (norm_nonneg _) (Real.exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ha.le) NNReal.zero_le_coe))).trans (h _)

theorem process_measurable (Q : Opens (Vec d)) (a : ℝ) (u f : C(Vec d, ℝ)) (t : ℝ≥0) :
    Measurable (stoppedPotentialProcess Q a u f t) := by
  have ht : Measurable (ContinuousPath.exitTimeTrunc (Q : Set (Vec d)) t) := by
    have hh := ((ContinuousPath.measurable_exitTime _ Q.isOpen).min
      (measurable_const (a := (t : ℝ≥0∞)))).ennreal_toNNReal
    simpa only [← ContinuousPath.coe_exitTimeTrunc_ennreal, ENNReal.toNNReal_coe] using hh
  exact continuous_value.measurable.comp (measurable_id.prodMk ht)

theorem process_integrable (Q : Opens (Vec d)) (ha : 0 < a) {b c : ℝ}
    (hu : ∀ y, ‖u y‖ ≤ b) (hf : ∀ y, ‖f y‖ ≤ c) (t : ℝ≥0) (μ : PathLaw d) :
    Integrable (stoppedPotentialProcess Q a u f t) μ.toMeasure :=
  Integrable.of_bound (process_measurable _ _ _ _ _).aestronglyMeasurable _
    (ae_of_all _ (process_bound Q ha hu hf t))

/-- Continuity of the stopped value along simultaneous path, time and domain limits. -/
theorem process_tendsto {ι : Type*} {l : Filter ι} {R : ι → Opens (Vec d)}
    {p : ι → Path} {w : Path} {t : ℝ≥0} {s : ι → ℝ≥0}
    (hp : Tendsto p l (𝓝 w)) (hs : Tendsto s l (𝓝 t))
    (he : Tendsto (fun i => ContinuousPath.exitTime (R i) (p i)) l
      (𝓝 (ContinuousPath.exitTime Q w))) :
    Tendsto (fun i => stoppedPotentialProcess (R i) a u f (s i) (p i)) l
      (𝓝 (stoppedPotentialProcess Q a u f t w)) := by
  have ht : Tendsto (fun i => ContinuousPath.exitTimeTrunc (R i) (s i) (p i)) l
      (𝓝 (ContinuousPath.exitTimeTrunc Q t w)) := by
    apply ENNReal.tendsto_coe.mp
    simp only [ContinuousPath.coe_exitTimeTrunc_ennreal]
    exact he.min (ENNReal.tendsto_coe.mpr hs)
  exact (continuous_value.tendsto _).comp (hp.prodMk_nhds ht)

theorem process_continuous_time (Q : Opens (Vec d)) (a : ℝ) (u f : C(Vec d, ℝ)) (w : Path) :
    Continuous (fun t => stoppedPotentialProcess Q a u f t w) :=
  continuous_iff_continuousAt.mpr fun _ =>
    process_tendsto (R := fun _ => Q) tendsto_const_nhds tendsto_id tendsto_const_nhds

end

end SpontaneousStochasticity.PathResults.StoppedLimit
