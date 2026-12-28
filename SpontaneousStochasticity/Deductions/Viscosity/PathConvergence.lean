module

public import SpontaneousStochasticity.Deductions.InterfacesViscous
import all SpontaneousStochasticity.Viscous.Exist.Occupation
import SpontaneousStochasticity.Stopped.Occupation
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! # Limits of discounted path occupations -/

public section

namespace SpontaneousStochasticity.Deductions.Viscosity

open Filter Homogenization MarkovProcess MeasureTheory Set Viscous
open scoped ENNReal NNReal Topology

variable {d : ℕ} {Q : Set (Vec d)}

local notation "Path" => ContinuousPath (Vec d)

private def survival (w : Path) : Set ℝ :=
  {t | 0 ≤ t ∧ ENNReal.ofReal t < ContinuousPath.exitTime Q w}

private theorem survival_meas (w : Path) : MeasurableSet (survival (Q := Q) w) :=
  measurableSet_Ici.inter (measurableSet_lt ENNReal.measurable_ofReal measurable_const)

private theorem survival_inside {w : Path} {t : ℝ} (ht : t ∈ survival (Q := Q) w) :
    w t.toNNReal ∈ Q :=
  ContinuousPath.mem_of_lt_exitTime Q w t.toNNReal ht.2

private theorem positive_integrable (w : Path) {a : ℝ} (ha : 0 < a) {f : Vec d → ℝ}
    (hf : Measurable f) {B : ℝ} (hb : ∀ x, ‖f x‖ ≤ B) :
    IntegrableOn (fun t : ℝ => Real.exp (-a * t) * f (w t.toNNReal)) (survival (Q := Q) w) := by
  apply ((Stopped.integrableOn_stopped_discount_exp ha).mono_set (fun _ ht => ht.1)).mul_const B
    |>.mono'
  · exact (Real.continuous_exp.comp (continuous_const.mul continuous_id)).aestronglyMeasurable.mul
      (hf.comp (w.continuous.measurable.comp measurable_real_toNNReal)).aestronglyMeasurable
  · exact Eventually.of_forall fun t => by
      rw [norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le]
      exact mul_le_mul_of_nonneg_left (hb _) (Real.exp_pos _).le

/-- Bounded convergence of loads on the interior passes to path occupations
at positive discount, regardless of the lifetime of the paths. -/
theorem positive_occupation_limit {μ : Measure Path} [IsProbabilityMeasure μ]
    (hQ : IsOpen Q) {a : ℝ} (ha : 0 < a) {F : ℕ → Vec d → ℝ} {f : Vec d → ℝ}
    (hF : ∀ n, Measurable (F n))
    {B : ℝ} (hB : 0 ≤ B) (hb : ∀ n x, ‖F n x‖ ≤ B)
    (ht : ∀ x ∈ Q, Tendsto (fun n => F n x) atTop (𝓝 (f x))) :
    Tendsto (fun n => ∫ w, occupationIntegral Q a (F n) w ∂μ) atTop
      (𝓝 (∫ w, occupationIntegral Q a f w ∂μ)) := by
  apply tendsto_integral_of_dominated_convergence (fun _ => B * a⁻¹)
    (fun n => (Stopped.measurable_occupationIntegral_stopped hQ a (hF n)).aestronglyMeasurable)
    (integrable_const _) (fun n => Eventually.of_forall
      (Stopped.norm_occupationIntegral_stopped_le ha hB (hb n))) ?_
  apply Eventually.of_forall
  intro w
  unfold occupationIntegral
  have hi : IntegrableOn (fun t => Real.exp (-a * t) * B) (Ici 0) :=
    (Stopped.integrableOn_stopped_discount_exp ha).mul_const B
  apply tendsto_integral_of_dominated_convergence (fun t => Real.exp (-a * t) * B)
    (fun n => (positive_integrable w ha (hF n) (hb n)).aestronglyMeasurable)
    (hi.mono_set (fun _ ht => ht.1))
  · exact fun n => Eventually.of_forall fun t => by
      rw [norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le]
      exact mul_le_mul_of_nonneg_left (hb n _) (Real.exp_pos _).le
  · apply ae_restrict_of_forall_mem (survival_meas w)
    intro t ht'
    exact (ht _ (survival_inside ht')).const_mul _

/-- At finite mean lifetime, letting the discount vanish is justified by
the integrable lifetime bound. -/
theorem zero_occupation_limit {μ : Measure Path} (hQ : IsOpen Q)
    (hmean : (∫⁻ w, ContinuousPath.exitTime Q w ∂μ) < ⊤)
    {a : ℕ → ℝ} (ha : ∀ n, 0 ≤ a n) (hat : Tendsto a atTop (𝓝 0))
    {f : Vec d → ℝ} (hf : Measurable f) {B : ℝ}
    (hb : ∀ x, |f x| ≤ B) :
    Tendsto (fun n => ∫ w, occupationIntegral Q (a n) f w ∂μ) atTop
      (𝓝 (∫ w, occupationIntegral Q 0 f w ∂μ)) := by
  have hm := (ContinuousPath.measurable_exitTime Q hQ).aemeasurable (μ := μ)
  apply tendsto_integral_of_dominated_convergence (fun w => B * (ContinuousPath.exitTime Q w).toReal)
    (fun n => (Stopped.measurable_occupationIntegral_stopped hQ (a n) hf).aestronglyMeasurable)
    ((integrable_toReal_of_lintegral_ne_top hm hmean.ne).const_mul B)
  · intro n
    filter_upwards [ae_lt_top' hm hmean.ne] with w hw
    have hvol : volume (survival (Q := Q) w) = ContinuousPath.exitTime Q w :=
      Viscous.volume_occupationTimes _
    have hnorm := norm_setIntegral_le_of_norm_le_const
      (s := survival (Q := Q) w) (f := fun t => Real.exp (-(a n) * t) * f (w t.toNNReal))
      (hvol ▸ hw) (fun t ht => Viscous.occupationIntegrand_bound (ha n) hb w ht.1)
    rw [Measure.real, hvol] at hnorm
    simpa only [occupationIntegral, survival, mul_comm] using hnorm
  · filter_upwards [ae_lt_top' hm hmean.ne] with w hw
    unfold occupationIntegral
    apply tendsto_integral_of_dominated_convergence (fun _ => B)
    · exact fun n => (Viscous.integrableOn_occupationIntegrand (ha n) hf hb hw.ne).aestronglyMeasurable
    · let : IsFiniteMeasure (volume.restrict {t : ℝ | 0 ≤ t ∧ ENNReal.ofReal t < ContinuousPath.exitTime Q w}) :=
        ⟨by rw [Measure.restrict_apply_univ, Viscous.volume_occupationTimes]; exact hw⟩
      exact integrable_const _
    · exact fun n => ae_restrict_of_forall_mem (survival_meas w)
        (fun t ht => Viscous.occupationIntegrand_bound (ha n) hb w ht.1)
    · apply Eventually.of_forall
      intro t
      have ht := ((Real.continuous_exp.tendsto (-(0 : ℝ) * t)).comp
        (hat.neg.mul_const t)).mul_const (f (w t.toNNReal))
      simpa using ht

/-- Positive discounts decreasing to zero recover the extended mean lifetime
from the unit occupation, without an a priori finiteness hypothesis. -/
theorem mean_exit (μ : Measure Path) [IsProbabilityMeasure μ] (hQ : IsOpen Q)
    {a : ℕ → ℝ} (ha : ∀ n, 0 < a n) (ham : Antitone a)
    (hat : Tendsto a atTop (𝓝 0)) {u : ℕ → ℝ} {u₀ : ℝ}
    (hu : ∀ n, u n = ∫ w, occupationIntegral Q (a n) (fun _ => 1) w ∂μ)
    (hut : Tendsto u atTop (𝓝 u₀)) :
    (∫⁻ w, ContinuousPath.exitTime Q w ∂μ) = ENNReal.ofReal u₀ := by
  let G (n : ℕ) (w : Path) := ENNReal.ofReal (occupationIntegral Q (a n) (fun _ => 1) w)
  have hG (n : ℕ) : Measurable (G n) := ENNReal.measurable_ofReal.comp
    (Stopped.measurable_occupationIntegral_stopped hQ _ measurable_const)
  have hinner (n : ℕ) (w : Path) : G n w =
      ∫⁻ t in survival (Q := Q) w, ENNReal.ofReal (Real.exp (-(a n) * t)) := by
    change ENNReal.ofReal (∫ t in survival (Q := Q) w, Real.exp (-(a n) * t) * 1) = _
    simp only [mul_one]
    rw [ofReal_integral_eq_lintegral_ofReal]
    · simpa only [IntegrableOn, mul_one] using positive_integrable (Q := Q) w (ha n)
        (f := fun _ => 1) measurable_const (B := 1) (fun _ => by simp)
    · exact Eventually.of_forall fun _ => (Real.exp_pos _).le
  have hmono (w : Path) : Monotone (fun n => G n w) := by
    intro m n hmn
    change G m w ≤ G n w
    rw [hinner, hinner]
    apply lintegral_mono_ae
    apply ae_restrict_of_forall_mem (survival_meas w)
    intro t ht
    exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right (neg_le_neg (ham hmn)) ht.1))
  have hs (w : Path) : (⨆ n, G n w) = ContinuousPath.exitTime Q w := by
    simp_rw [hinner]
    rw [← lintegral_iSup']
    · have hpoint : ∀ t : ℝ, 0 ≤ t →
          (⨆ n : ℕ, ENNReal.ofReal (Real.exp (-(a n) * t))) = 1 := by
        intro t ht
        have hm : Monotone (fun n => ENNReal.ofReal (Real.exp (-(a n) * t))) := by
          intro m n hmn
          exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr
            (mul_le_mul_of_nonneg_right (neg_le_neg (ham hmn)) ht))
        apply tendsto_nhds_unique (tendsto_atTop_iSup hm)
        simpa using ENNReal.tendsto_ofReal
          ((Real.continuous_exp.tendsto (-(0 : ℝ) * t)).comp (hat.neg.mul_const t))
      rw [lintegral_congr_ae (ae_restrict_of_forall_mem (survival_meas w)
        (fun t ht => hpoint t ht.1)), setLIntegral_one, survival, Viscous.volume_occupationTimes]
    · exact fun n => (ENNReal.measurable_ofReal.comp
        (Real.continuous_exp.comp (continuous_const.mul continuous_id)).measurable).aemeasurable
    · exact ae_restrict_of_forall_mem (survival_meas w) (fun t ht m n hmn =>
        ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr
          (mul_le_mul_of_nonneg_right (neg_le_neg (ham hmn)) ht.1)))
  have he (n : ℕ) : ∫⁻ w, G n w ∂μ = ENNReal.ofReal (u n) := by
    rw [hu, ofReal_integral_eq_lintegral_ofReal]
    · exact Integrable.of_bound (Stopped.measurable_occupationIntegral_stopped hQ _ measurable_const
        |>.aestronglyMeasurable) ((a n)⁻¹)
        (Eventually.of_forall fun w => by
          simpa using Stopped.norm_occupationIntegral_stopped_le (Q := Q) (ha n)
            (b := 1) zero_le_one (f := fun _ => 1) (fun _ => by simp) w)
    · exact Eventually.of_forall fun w => integral_nonneg (fun _ => by positivity)
  rw [← lintegral_congr hs, lintegral_iSup hG (fun m n hmn w => hmono w hmn)]
  have hm : Monotone (fun n => ∫⁻ w, G n w ∂μ) :=
    fun m n hmn => lintegral_mono fun w => hmono w hmn
  apply tendsto_nhds_unique (tendsto_atTop_iSup hm)
  exact (ENNReal.tendsto_ofReal hut).congr fun n => (he n).symm

end SpontaneousStochasticity.Deductions.Viscosity
