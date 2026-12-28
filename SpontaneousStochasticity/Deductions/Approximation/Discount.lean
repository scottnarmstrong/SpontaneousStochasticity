module

public import SpontaneousStochasticity.Deductions.InterfacesViscous
import SpontaneousStochasticity.Stopped.Occupation
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! # Discounted occupation and fast exits in Proposition 7.8 -/

public section

namespace SpontaneousStochasticity.Deductions.Approximation

open Filter Homogenization MarkovProcess MeasureTheory PathResults Set Yaglom
open scoped ENNReal NNReal Topology Matrix.Norms.Elementwise

variable {d : ℕ}

private theorem discount_interval {a t : ℝ} (ht : 0 ≤ t) :
    a * (∫ s in Ico (0 : ℝ) t, Real.exp (-a * s)) = 1 - Real.exp (-a * t) := by
  have hd (s : ℝ) : HasDerivAt (fun r : ℝ => Real.exp (-a * r))
      (-a * Real.exp (-a * s)) s := by
    simpa only [mul_comm (Real.exp _), mul_one, id_eq] using
      (((hasDerivAt_id s).const_mul (-a)).exp)
  have hc : Continuous (fun s : ℝ => -a * Real.exp (-a * s)) := by fun_prop
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun s _ => hd s) (hc.intervalIntegrable 0 t)
  rw [intervalIntegral.integral_of_le ht, integral_const_mul, mul_zero, Real.exp_zero] at h
  rw [integral_Ico_eq_integral_Ioc]
  linarith only [h, neg_mul a (∫ s in Ioc (0 : ℝ) t, Real.exp (-a * s))]

private theorem occupation_one {Q : Set (Vec d)} {f : Vec d → ℝ} (hf : ∀ x ∈ Q, f x = 1)
    (a : ℝ) (w : ContinuousPath (Vec d)) :
    Viscous.occupationIntegral Q a f w = Viscous.occupationIntegral Q a (fun _ => 1) w := by
  apply setIntegral_congr_fun (measurableSet_Ici.inter
    (measurableSet_lt ENNReal.measurable_ofReal measurable_const))
  intro s hs
  dsimp only
  rw [hf _ (ContinuousPath.mem_of_lt_exitTime Q w s.toNNReal hs.2)]

/-- Markov's inequality for the exit transform at discount 1/T, including
paths with infinite exit time. -/
theorem fast_exit (P : PathLaw d) {Q : Set (Vec d)} (hQ : IsOpen Q)
    {f : Vec d → ℝ} (hf : ∀ x ∈ Q, f x = 1) (T : ℝ≥0) (hT : 0 < T) :
    P.toMeasure.real {w | ContinuousPath.exitTime Q w ≤ (T : ℝ≥0∞)} ≤
      Real.exp 1 * (1 - (T : ℝ)⁻¹ *
        ∫ w, Viscous.occupationIntegral Q (T : ℝ)⁻¹ f w ∂P.toMeasure) := by
  let a := (T : ℝ)⁻¹
  have ht : 0 < (T : ℝ) := hT
  have ha : 0 < a := inv_pos.mpr ht
  let F := Viscous.occupationIntegral Q a (fun _ => 1)
  have hi : Integrable F P.toMeasure := (integrable_const (1 * a⁻¹)).mono'
    (Stopped.measurable_occupationIntegral_stopped hQ a measurable_const).aestronglyMeasurable
    (Eventually.of_forall (Stopped.norm_occupationIntegral_stopped_le ha zero_le_one
      (fun _ => norm_one.le)))
  let A := {w : ContinuousPath (Vec d) | ContinuousPath.exitTime Q w ≤ (T : ℝ≥0∞)}
  have hm : MeasurableSet A :=
    measurableSet_le (ContinuousPath.measurable_exitTime Q hQ) measurable_const
  simp_rw [occupation_one hf]
  have hb : ∀ w, A.indicator (fun _ => (1 : ℝ)) w ≤ Real.exp 1 * (1 - a * F w) := by
    intro w
    by_cases hw : w ∈ A
    · rw [indicator_of_mem hw]
      have hle : F w ≤ ∫ s in Ico (0 : ℝ) T, Real.exp (-a * s) := by
        simp only [F, Viscous.occupationIntegral, mul_one]
        refine setIntegral_mono_set (Stopped.integrableOn_stopped_discount_exp ha |>.mono_set
          (Ico_subset_Ici_self)) (Eventually.of_forall fun _ => (Real.exp_pos _).le) ?_
        apply Eventually.of_forall
        rintro s ⟨hs, he⟩
        have hst : ENNReal.ofReal s < (T : ℝ≥0∞) := lt_of_lt_of_le he hw
        have hreal := (ENNReal.toReal_lt_toReal ENNReal.ofReal_ne_top ENNReal.coe_ne_top).mpr hst
        exact ⟨hs, by simpa [ENNReal.toReal_ofReal hs] using hreal⟩
      have h := (mul_le_mul_of_nonneg_left hle ha.le).trans_eq (discount_interval ht.le)
      rw [neg_mul, show a * T = 1 from inv_mul_cancel₀ ht.ne'] at h
      exact le_trans (b := Real.exp 1 * Real.exp (-1)) (by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero])
        (mul_le_mul_of_nonneg_left (by linarith only [h] : Real.exp (-1) ≤ 1 - a * F w)
          (Real.exp_pos 1).le)
    rw [indicator_of_notMem hw]
    have hn : ‖F w‖ ≤ 1 * a⁻¹ :=
      Stopped.norm_occupationIntegral_stopped_le ha zero_le_one (fun _ => norm_one.le) w
    apply mul_nonneg (Real.exp_pos _).le
    apply sub_nonneg.mpr
    exact (mul_le_mul_of_nonneg_left ((le_abs_self _).trans hn) ha.le).trans_eq
      (by rw [one_mul, mul_inv_cancel₀ ha.ne'])
  have h := integral_mono ((integrable_const _).indicator hm)
    (((integrable_const _).sub (hi.const_mul a)).const_mul _) hb (μ := P.toMeasure)
  rw [integral_indicator hm, setIntegral_const, smul_eq_mul, mul_one, integral_const_mul] at h
  simp only [Pi.sub_apply] at h
  rw [integral_sub (integrable_const _) (hi.const_mul a), integral_const_mul,
    integral_const, probReal_univ, one_smul] at h
  exact h

end SpontaneousStochasticity.Deductions.Approximation
