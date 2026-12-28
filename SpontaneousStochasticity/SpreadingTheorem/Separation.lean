module

public import SpontaneousStochasticity.Statements.Defs.RescaledTimeLaw
public import Homogenization.Ambient.Euclidean
public import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Tactic.NormNum

/-! # Separation from uniform closed-ball bounds -/

public section

namespace SpontaneousStochasticity.SpreadingTheorem

open Homogenization MarkovProcess MeasureTheory Set
open scoped ENNReal NNReal

/-- Condition on the second path and take the complement of the closed
separation ball, so the resulting separation inequality is strict. -/
theorem spreading_separation_prob {d : ℕ} {gamma cstar : ℝ}
    (hg : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32) (hcstar : 0 < cstar)
    (t : ℝ≥0) (ht : 0 < t) (L : PathLaw d) (r : ℝ)
    (h : ∀ y : Vec d, (rescaledTimeLaw hg hcstar t ht L).toMeasure
      {z | euclideanDist z y ≤ r} ≤ (1 / 4 : ℝ≥0∞)) :
    (3 / 4 : ℝ≥0∞) ≤ (L.toMeasure.prod L.toMeasure)
      {w : ContinuousPath (Vec d) × ContinuousPath (Vec d) |
        r * inviscidSpreadingLength hg hcstar t < euclideanNorm (w.1 t - w.2 t)} := by
  let R := inviscidSpreadingLength hg hcstar t
  have hR : 0 < R := by
    unfold R inviscidSpreadingLength
    exact Real.rpow_pos_of_pos
      (mul_pos (Real.sqrt_pos.2 (div_pos hcstar hg.1)) (NNReal.coe_pos.2 ht)) _
  let f (w : ContinuousPath (Vec d)) : Vec d := R⁻¹ • w t
  let F (w : ContinuousPath (Vec d) × ContinuousPath (Vec d)) := euclideanDist (f w.1) (f w.2)
  let S := {w | F w ≤ r}
  let mu := L.toMeasure
  have hf : Continuous f := (ContinuousPath.continuous_eval t).const_smul R⁻¹
  have hd : Continuous (fun w : Vec d × Vec d => euclideanDist w.1 w.2) := by
    simp_rw [euclideanDist_eq_norm_sub_ofVec]
    have he : Continuous (HilbertVec.ofVec : Vec d → HilbertVec d) :=
      PiLp.continuous_toLp 2 _
    exact ((he.comp continuous_fst).sub (he.comp continuous_snd)).norm
  have hS : MeasurableSet S :=
    measurableSet_le (hd.comp (hf.prodMap hf)).measurable measurable_const
  have hsmall : (mu.prod mu) S ≤ (1 / 4 : ℝ≥0∞) := by
    rw [Measure.prod_apply_symm hS]
    refine (lintegral_mono (g := fun _ => (1 / 4 : ℝ≥0∞)) fun w => ?_).trans_eq ?_
    · have hB : MeasurableSet {z : Vec d | euclideanDist z (f w) ≤ r} :=
        measurableSet_le (hd.comp (continuous_id.prodMk continuous_const)).measurable measurable_const
      change mu (f ⁻¹' {z | euclideanDist z (f w) ≤ r}) ≤ _
      rw [← Measure.map_apply hf.measurable hB]
      exact h (f w)
    · simp [mu]
  have he : {w : ContinuousPath (Vec d) × ContinuousPath (Vec d) |
      r * R < euclideanNorm (w.1 t - w.2 t)} = Sᶜ := by
    ext w
    change r * R < euclideanNorm (w.1 t - w.2 t) ↔ ¬ F w ≤ r
    rw [not_le]
    change _ ↔ r < euclideanDist (R⁻¹ • w.1 t) (R⁻¹ • w.2 t)
    rw [euclideanDist_smul, abs_of_nonneg (inv_nonneg.2 hR.le), ← div_eq_inv_mul,
      lt_div_iff₀ hR]
    rfl
  change _ ≤ (mu.prod mu) _
  rw [he, prob_compl_eq_one_sub hS]
  calc
    (3 / 4 : ℝ≥0∞) = 1 - 1 / 4 := by
      have hof (a : ℝ) : ENNReal.ofReal (a / 4) = ENNReal.ofReal a / 4 := by
        rw [ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 4), ENNReal.ofReal_ofNat]
      rw [← ENNReal.ofReal_ofNat (n := 3), ← hof 3,
        ← ENNReal.ofReal_one, ← hof 1,
        ← ENNReal.ofReal_sub 1 (by norm_num : (0 : ℝ) ≤ 1 / 4)]
      norm_num
    _ ≤ _ := tsub_le_tsub_left hsmall _

end SpontaneousStochasticity.SpreadingTheorem
