module

public import SpontaneousStochasticity.Deductions.InterfacesSteps
public import SpontaneousStochasticity.PathResults.Diffusive.Constants
import SpontaneousStochasticity.Threshold.Moments
import SpontaneousStochasticity.Threshold.Admissibility
import SpontaneousStochasticity.Model.OmegaReg.BorelCantelli

/-! # The translated threshold on its full finite event -/

public section

namespace SpontaneousStochasticity.Deductions.Thresholds

open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section5.Support Algsuperdiff.Section4.Support
open Homogenization MarkovProcess MeasureTheory Set PathResults Gauss Viscous
open scoped ENNReal NNReal

noncomputable section

open Threshold PathResults.Diffusive Filter
open scoped Topology

private theorem ae_exitThreshold_lt_top {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {S : Ω → ℝ≥0∞} {a u0 : ℝ} (ha : 0 < a)
    (hS : ∀ u ≥ u0, μ {j | ENNReal.ofReal u < S j} ≤ ENNReal.ofReal (Real.exp (-(a * u)))) :
    ∀ᵐ j ∂μ, S j < ⊤ := by
  have hlim : Tendsto (fun u : ℝ => ENNReal.ofReal (Real.exp (-(a * u)))) atTop (𝓝 0) := by
    simpa only [ENNReal.ofReal_zero, Function.comp_apply, id_eq] using ENNReal.tendsto_ofReal
      (Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop ha))
  have hzero : μ {j | S j = ⊤} = 0 := by
    apply le_antisymm _ bot_le
    apply ge_of_tendsto hlim
    filter_upwards [eventually_ge_atTop u0] with u hu
    refine (measure_mono ?_).trans (hS u hu)
    intro j hj
    change S j = ⊤ at hj
    change ENNReal.ofReal u < S j
    rw [hj]
    exact ENNReal.ofReal_lt_top
  rw [ae_iff]
  simpa only [not_lt_top_iff] using hzero

private theorem real_exit_tail_of_ennreal {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {S : Ω → ℝ≥0∞} (hfin : ∀ᵐ j ∂μ, S j < ⊤) {u : ℝ} (hu : 0 ≤ u) :
    μ {j | u < (S j).toReal} = μ {j | ENNReal.ofReal u < S j} := by
  apply measure_congr
  filter_upwards [hfin] with j hj
  exact propext (ENNReal.ofReal_lt_iff_lt_toReal hu hj.ne).symm

/-- Proposition 7.10 and Lemma 7.11 use the same threshold for either sign. -/
@[expose] def viscousBounds {d : ℕ} (_hd : 2 ≤ d) {γ cstar : ℝ} {P : ProbabilityMeasure (ShellSequence d)}
    (hg : 0 < γ ∧ γ ≤ 1/32) (hP : ShellLaw d γ cstar P) (p : ExitParameters) (c C : ℝ) : Prop :=
  ∀ (ν : Ioi (0 : ℝ)) (m : ℤ) (z : Vec d),
        Measurable (threshold hP p ν m z) ∧ P.toMeasure.map (threshold hP p ν m z) = P.toMeasure.map (threshold hP p ν m 0) ∧
        P.toMeasure {j | j ∈ OmegaReg d γ ∧ threshold hP p ν m z j < ⊤} = 1 ∧
        (∀ u : ℝ, onset p ≤ u → P.toMeasure {j | ENNReal.ofReal u < threshold hP p ν m z j} ≤
          ENNReal.ofReal (Real.exp (-(c * γ⁻¹ * gaussianLogScale γ ^ (-6 : ℤ) * u)))) ∧
        (∀ u : ℝ, 0 ≤ u → P.toMeasure {j | ENNReal.ofReal u < threshold hP p ν m z j} ≤
          ENNReal.ofReal (C * Real.exp (-c * u))) ∧
        (∀ q : ℝ, 1 ≤ q → q ≤ c * γ⁻¹ * gaussianLogScale γ ^ (-6 : ℤ) →
          eLpNorm (fun j => (threshold hP p ν m z j).toReal) (ENNReal.ofReal q) P.toMeasure ≤ ENNReal.ofReal C) ∧
        ∀ j : OmegaReg d γ, threshold hP p ν m z j.1 < ⊤ → ∀ neg : Bool, ∀ L : Vec d → PathLaw d,
          IsViscousPathFamily hg (if neg then Gauge.negateOmegaReg j else j) ν L →
          ∀ t : ℝ≥0, 0 < t →
            let b := displacementMinScale ν.1 cstar γ t m
            threshold hP p ν m z j.1 ≤ ENNReal.ofReal b →
            ∀ x ∈ openCube z ((3 : ℝ) ^ (m - 1)),
              (L x).toMeasure {w |
                ContinuousPath.exitTime (openCube z ((3 : ℝ) ^ m)) w ≤ (t : ℝ≥0∞)} ≤
                ENNReal.ofReal (Real.exp (-c * b))

/-- Proposition 7.10 and Lemma 7.11. The depth tail controls the translated law,
and the signed exit estimate holds everywhere on the regular finite event. -/
theorem viscous {d : ℕ} {hd : 2 ≤ d} {γ cstar : ℝ} {P : ProbabilityMeasure (ShellSequence d)}
    {hg : 0 < γ ∧ γ ≤ 1/32} {hP : ShellLaw d γ cstar P} {p : ExitParameters} {c C : ℝ}
    (h : exitEstimates hd hg hP p c C) (hc : 0 < c) (hC : 0 < C)
    (hu : c ≤ C⁻¹ / (2 * onset p)) (hi : c ≤ C⁻¹)
    (hr : 2 * Real.log 2 * C ≤ exitThresholdRate γ) (hr1 : 1 ≤ exitThresholdRate γ)
    {U : ℝ} (he : Real.exp (c * onset p) ≤ U) (hm : onset p + 4 ≤ U) :
    viscousBounds hd hg hP p c U := by
  intro ν m z
  let S := threshold hP p ν m z
  obtain ⟨hy, _, htrans, _, hex⟩ := h ν m
  have hs : Measurable S := (measurable_exitThreshold _ _).comp (hy z)
  have ht := threshold_tail h hC hu hr ν m z
  let a := c * γ⁻¹ * gaussianLogScale γ ^ (-6 : ℤ)
  have hca : c ≤ a := by
    unfold a
    rw [mul_assoc]
    exact le_mul_of_one_le_right hc.le hr1
  have ha := hc.trans_le hca
  have hf := ae_exitThreshold_lt_top P.toMeasure ha (u0 := onset p)
    (S := S) (fun u hu => by simpa only [neg_mul] using ht u hu)
  have ho := (onset_pos p).le
  refine ⟨hs, map_exitThreshold_translate hP p.delta _ hy htrans z, ?_, ht, ?_, ?_, ?_⟩
  · have hreg := (mem_ae_iff_prob_eq_one (Model.omegaReg_measurableSet γ)).2
      (Model.omegaReg_measure_eq_one P hP)
    exact (mem_ae_iff_prob_eq_one ((Model.omegaReg_measurableSet γ).inter
      (measurableSet_lt hs measurable_const))).1 (inter_mem hreg hf)
  · intro u hu'
    refine (measure_exitThreshold_gt_le_uniform P.toMeasure S hc hca ho
      (fun r hr' => by simpa only [neg_mul] using ht r hr') u hu').trans ?_
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right he (Real.exp_pos _).le)
  · intro q hq hq'
    refine (eLpNorm_exit_moment_le P.toMeasure hs.ennreal_toReal
      (fun _ => ENNReal.toReal_nonneg) ho hq ha (fun u hu' => ?_)).trans ?_
    · rw [real_exit_tail_of_ennreal P.toMeasure hf (ho.trans hu')]
      simpa only [neg_mul] using ht u hu'
    · apply ENNReal.ofReal_le_ofReal
      exact (add_le_add_right ((div_le_iff₀ ha).mpr
        (mul_le_mul_of_nonneg_left hq' (by norm_num : (0 : ℝ) ≤ 4))) _).trans hm
  intro j hj neg L hL t ht' b hb x hx
  let : NeZero d := ⟨by omega⟩
  let Y := exitDepth hP p ν m z j.1
  have hfin : Y ≠ ⊤ := by
    intro hy'
    change exitThreshold p.delta γ Y < ⊤ at hj
    simp [exitThreshold, hy'] at hj
  obtain ⟨K, hK⟩ := viscous_admissible_exit_family hd hg j ν neg L hL
  refine ((hex z j Y.toNat (ENat.natCast_toNat hfin).symm neg L K hK).2 t ht' hb x hx).trans ?_
  have hb0 : 0 ≤ b := by
    by_contra! hneg
    rw [ENNReal.ofReal_of_nonpos hneg.le] at hb
    have hz := nonpos_iff_eq_zero.mp hb
    change exitThreshold p.delta γ Y = 0 at hz
    rw [← ENat.natCast_toNat hfin, exitThreshold_natCast] at hz
    have := p.delta.2.1
    unfold exitThresholdCoefficient at hz
    exact (ENNReal.ofReal_pos.mpr (by positivity)).ne' hz
  apply ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr _)
  rw [div_eq_mul_inv, mul_comm (-b), mul_neg, neg_mul]
  exact neg_le_neg (mul_le_mul_of_nonneg_right hi hb0)
