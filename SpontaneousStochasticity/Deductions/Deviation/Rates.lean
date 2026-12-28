module

public import SpontaneousStochasticity.Deductions.Deviation.Moment
import SpontaneousStochasticity.Cellprob.RegularLaw

/-! # Absorbing the logarithmic errors -/

@[expose] public section

namespace SpontaneousStochasticity.Deductions.Deviation

open Homogenization MarkovProcess MeasureTheory Set Gauss Viscous Sharp Sharp.Flip PathResults
open scoped ENNReal NNReal ComplexConjugate

noncomputable section

variable {d : ℕ} {γ cstar : ℝ}

open Filter
open scoped Topology

def rate (d : ℕ) (γ : ℝ) := γ * gaussianLogScale γ ^ (9 + (d : ℝ)/2)

def coefficient (C H : ℝ) := 12 * (72 * C^2 + 4) + 3 * H

def gain (cstar c : ℝ) := c / (Real.exp 6 * Real.sqrt cstar)

/-- Uniform absorption at small disorder, as in Step 4. -/
theorem threshold (d : ℕ) (C H a : ℝ) (ha : 0 < a) :
    ∃ g : Ioc (0 : ℝ) (1/32), ∀ γ : ℝ, 0 < γ → γ ≤ g.val →
      coefficient C H * rate d γ ≤ a * Real.sqrt γ := by
  have ht := (gaussian_rpow_logScale_tendsto_zero (a := 1/2) (b := 9 + (d : ℝ)/2)
    (by norm_num) (by positivity)).const_mul (coefficient C H)
  rw [mul_zero] at ht
  obtain ⟨g,hg,hg',h⟩ := gaussian_exists_gamma_threshold (ht.eventually_le_const ha)
  refine ⟨⟨g,hg,hg'⟩, fun γ hp he => ?_⟩
  have hk := mul_le_mul_of_nonneg_right (h γ hp he) (Real.sqrt_nonneg γ)
  rw [← Real.sqrt_eq_rpow, mul_assoc, mul_right_comm (Real.sqrt γ),
    Real.mul_self_sqrt hp.le, ← mul_assoc] at hk
  simpa only [rate, mul_assoc] using hk

/-- A spreading length of at least one forces a lower bound on the observation time. -/
theorem time_lower (hg : 0 < γ ∧ γ ≤ 1/32) (hc : 0 < cstar)
    (t : ℝ≥0) (ht : 0 < t) (hR : 1 ≤ inviscidSpreadingLength hg hc t) :
    Real.sqrt γ ≤ Real.sqrt cstar * t := by
  have he : 0 < 2 - γ := by linarith [hg.2]
  have h := Real.one_le_rpow hR he.le
  change 1 ≤ ((Real.sqrt (cstar / γ) * (t : ℝ)) ^ (1 / (2 - γ))) ^ (2 - γ) at h
  rw [← Real.rpow_mul (by positivity : 0 ≤ Real.sqrt (cstar / γ) * (t : ℝ)),
    div_mul_cancel₀ _ he.ne', Real.rpow_one, Real.sqrt_div hc.le,
    div_mul_eq_mul_div, le_div_iff₀ (Real.sqrt_pos.mpr hg.1), one_mul] at h
  exact h

/-- The first moment of the signal dominates the combined errors at small disorder. -/
theorem absorb {C H a R t Y : ℝ} (hg : 0 < γ) (hc : 0 < cstar)
    (ha : 0 < a) (hR : R ∈ Ico (1 : ℝ) 3)
    (ht : Real.sqrt γ ≤ Real.sqrt cstar * t)
    (small : coefficient C H * rate d γ ≤ gain cstar a / 2 * Real.sqrt γ)
    (bound : a * t ≤ Real.exp 6 * R / 4 *
      (2 * (Y + 6 * budget C γ) + 3 * H * rate d γ)) :
    gain cstar a / 4 * Real.sqrt γ ≤ Y := by
  have hl := gaussianLogScale_ge_one γ
  have hlog := Real.rpow_le_rpow_of_exponent_le hl
    (by simp; positivity : (9 : ℝ) ≤ 9 + (d : ℝ)/2)
  rw [show (9 : ℝ) = ↑(9 : ℕ) by norm_num, Real.rpow_natCast] at hlog
  norm_num at hlog
  have hb : budget C γ ≤ (72 * C^2 + 4) * rate d γ := by
    unfold budget rate
    rw [mul_assoc (72 * C^2 + 4)]
    gcongr
  have hv : 0 ≤ rate d γ := by
    unfold rate
    exact mul_nonneg hg.le (Real.rpow_nonneg (by linarith) _)
  have hp := Real.exp_pos 6
  have ht' : 0 < t := pos_of_mul_pos_right ((Real.sqrt_pos.mpr hg).trans_le ht) (by positivity)
  have hR' : 0 < R := lt_of_lt_of_le zero_lt_one hR.1
  have hpos : 0 < 2 * (Y + 6 * budget C γ) + 3 * H * rate d γ :=
    pos_of_mul_pos_right ((mul_pos ha ht').trans_le bound) (by positivity)
  have hmain : gain cstar a * Real.sqrt γ ≤ 2 * (Y + 6 * budget C γ) + 3 * H * rate d γ := by
    calc
      _ ≤ gain cstar a * (Real.sqrt cstar * t) :=
        mul_le_mul_of_nonneg_left ht (by unfold gain; positivity)
      _ = a * t / Real.exp 6 := by unfold gain; field_simp
      _ ≤ _ := by
        rw [div_le_iff₀ hp, mul_comm _ (Real.exp 6)]
        exact bound.trans (mul_le_mul_of_nonneg_right
          (by nlinarith [hR.2] : Real.exp 6 * R / 4 ≤ Real.exp 6) hpos.le)
  unfold coefficient at small
  linarith

/-- Each of the two squared losses contributes at most three times its mean bound. -/
theorem mean_cost [MeasurableSpace (ProbabilityMeasure (Vec d))]
    [BorelSpace (ProbabilityMeasure (Vec d))] {P : ProbabilityMeasure (ShellSequence d)}
    (hP : ShellLaw d γ cstar P) (i : Fin d)
    {L : OmegaReg d γ → ProbabilityMeasure (Vec d)} (hm : Measurable L) (B : ℝ)
    (h : ∀ n ∈ ({1, 2} : Set ℝ), (∫ j, loss i n (L j) ∂regLaw γ P) ≤ B) :
    (∫ j, cost i (L j) ∂regLaw γ P) ≤
      (∫ j, detector i (L j) ∂regLaw γ P) + 6 * B := by
  let : IsProbabilityMeasure (regLaw γ P) := Cellprob.cellprob_isProbabilityMeasure_regular P hP
  have hi (n : ℝ) : Integrable (fun j => loss i n (L j)) (regLaw γ P) :=
    Integrable.of_bound ((loss_cont i n).measurable.comp hm).aestronglyMeasurable 4
      (ae_of_all _ fun j => by simpa [abs_of_nonneg (loss_mem i n (L j)).1] using
        (loss_mem i n (L j)).2)
  have hy : Integrable (fun j => detector i (L j)) (regLaw γ P) :=
    Integrable.of_bound ((detector_continuous i).measurable.comp hm).aestronglyMeasurable 1
      (ae_of_all _ fun j => by simpa [abs_of_nonneg (detector_mem i (L j)).1] using
        (detector_mem i (L j)).2)
  unfold cost
  have he := integral_add hy (((hi 1).add (hi 2)).const_mul 3)
  simp only [Pi.add_apply] at he
  rw [he, integral_const_mul, integral_add (hi 1) (hi 2)]
  linarith [h 1 (by simp), h 2 (by simp)]

end
end SpontaneousStochasticity.Deductions.Deviation
