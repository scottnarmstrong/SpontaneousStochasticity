module

public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Homogenization.Ambient.HilbertFinite
import SpontaneousStochasticity.Endpoint.DefectLimit
import Homogenization.Ambient.CoefficientFieldHilbert
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! # The weighted commutator estimate forces a zero limit -/

public section

namespace SpontaneousStochasticity.Domain

open Filter Homogenization MeasureTheory
open scoped ENNReal Topology

variable {d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)
local notation "Y" => EuclideanSpace ℂ (Fin d)

private theorem domain_norm_re_components (z : Y) :
    ‖HilbertVec.ofVec (fun i => (z i).re)‖ ≤ ‖z‖ := by
  rw [PiLp.norm_eq_of_L2, PiLp.norm_eq_of_L2]
  apply Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ => ?_)
  exact pow_le_pow_left₀ (norm_nonneg _) (Complex.abs_re_le_norm _) _

private theorem domain_abs_integral_commutator_le (χ : E → ℝ) (M : ℝ)
    (hM : 0 ≤ M) (hχ : ∀ x, |χ x| ≤ M)
    (F G : E → Y) (hF : MemLp F 2 volume) (hG : MemLp G 2 volume) :
    |∫ x, χ x * vecDot (fun i => (F x i).re) (fun i => (G x i).re)| ≤
      M * (lpNorm F 2 volume * lpNorm G 2 volume) := by
  have hpt (x : E) :
      |χ x * vecDot (fun i => (F x i).re) (fun i => (G x i).re)| ≤
        M * (‖F x‖ * ‖G x‖) := by
    have h := abs_real_inner_le_norm (HilbertVec.ofVec (fun i => (F x i).re))
      (HilbertVec.ofVec (fun i => (G x i).re))
    rw [HilbertVec.inner_def] at h
    change |vecDot (fun i => (F x i).re) (fun i => (G x i).re)| ≤ _ at h
    rw [abs_mul]
    exact mul_le_mul (hχ x) (h.trans (mul_le_mul (domain_norm_re_components (F x))
      (domain_norm_re_components (G x)) (norm_nonneg _) (norm_nonneg _))) (abs_nonneg _) hM
  have hInt : Integrable (fun x => M * (‖F x‖ * ‖G x‖)) :=
    (hF.norm.integrable_mul hG.norm).const_mul M
  refine abs_integral_le_integral_abs.trans ((integral_mono_of_nonneg
    (.of_forall fun _ => abs_nonneg _) hInt (.of_forall hpt)).trans ?_)
  rw [integral_const_mul]
  apply mul_le_mul_of_nonneg_left _ hM
  have hpq : Real.HolderConjugate 2 2 := by norm_num [Real.holderConjugate_iff]
  have h := integral_mul_norm_le_Lp_mul_Lq hpq
    (by simpa only [ENNReal.ofReal_ofNat] using hF)
    (by simpa only [ENNReal.ofReal_ofNat] using hG)
  rw [lpNorm_eq_integral_norm_rpow_toReal (by norm_num) (by simp) hF.aestronglyMeasurable,
    lpNorm_eq_integral_norm_rpow_toReal (by norm_num) (by simp) hG.aestronglyMeasurable]
  simpa only [ENNReal.toReal_ofNat, one_div] using h

/-- Step 5's harmonic-weight argument on the localized matrix fields.
The value of a convergent cutoff commutator is zero whenever its two
L² factors satisfy the endpoint series estimate. -/
theorem domain_endpoint_zero_of_commutator_series (χ : E → ℝ) (M : ℝ)
    (hM : 0 ≤ M) (hχ : ∀ x, |χ x| ≤ M)
    (F G : ℕ → E → Y) (hF : ∀ n, MemLp (F n) 2 volume) (hG : ∀ n, MemLp (G n) 2 volume)
    (hseries : Summable (fun n => lpNorm (F n) 2 volume * lpNorm (G n) 2 volume / (1 + (n : ℝ))))
    (D : ℝ) (hD : Tendsto (fun n => ∫ x, χ x *
      vecDot (fun i => (F n x i).re) (fun i => (G n x i).re)) atTop (𝓝 D)) :
    D = 0 := by
  apply Endpoint.eq_zero_of_tendsto_of_summable_endpoint_defect hD
  refine Summable.of_nonneg_of_le (fun n => div_nonneg (abs_nonneg _) (by positivity))
    (fun n => ?_) (hseries.mul_left M)
  rw [← mul_div_assoc]
  exact div_le_div_of_nonneg_right
    (domain_abs_integral_commutator_le χ M hM hχ (F n) (G n) (hF n) (hG n)) (show (0 : ℝ) ≤ 1 + (n : ℝ) by positivity)

end SpontaneousStochasticity.Domain
