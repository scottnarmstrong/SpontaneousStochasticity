module

public import Mathlib.MeasureTheory.Integral.MeanInequalities
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

/-! # The common moment of the two signed normalization factors -/

public section

namespace SpontaneousStochasticity.Bilinear

open MeasureTheory
open scoped ENNReal

/-- Convert the individual 16/3 moments of the two amplifiers into
the 4/3 moment of the squared common factor. This is a Hölder step. -/
theorem bilinear_pair_factor_moment {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {H Z : Ω → ℝ≥0∞}
    (hH : Measurable H) (hZ : Measurable Z) :
    ((∫⁻ ω, (((1 + H ω) * Z ω) ^ (2 : ℕ)) ^ (4 / 3 : ℝ) ∂μ) ^ (3 / 4 : ℝ)) ≤
      (((2 : ℝ≥0∞) ^ (16 / 3 : ℝ) * (1 + ∫⁻ ω, H ω ^ (16 / 3 : ℝ) ∂μ)) *
        (∫⁻ ω, Z ω ^ (16 / 3 : ℝ) ∂μ)) ^ (3 / 8 : ℝ) := by
  let p : ℝ := 16 / 3
  let q : ℝ := 8 / 3
  let F (ω : Ω) := (1 + H ω) ^ q
  let G (ω : Ω) := Z ω ^ q
  have hsum (ω : Ω) : (1 + H ω) ^ p ≤ (2 : ℝ≥0∞) ^ p * (1 + H ω ^ p) := by
    rcases le_total (H ω) 1 with h | h
    · have h' : (1 + H ω) ^ p ≤ (2 : ℝ≥0∞) ^ p :=
        ENNReal.rpow_le_rpow (by simpa only [one_add_one_eq_two] using add_le_add_right h 1)
          (by norm_num [p])
      exact h'.trans (le_mul_of_one_le_right' (le_add_right le_rfl))
    · have h' : (1 + H ω) ^ p ≤ ((2 : ℝ≥0∞) * H ω) ^ p := by
        apply ENNReal.rpow_le_rpow _ (by norm_num [p])
        rw [two_mul]
        exact add_le_add_left h _
      rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num [p])] at h'
      exact h'.trans (mul_le_mul_right (le_add_left le_rfl) _)
  have hFB : (∫⁻ ω, (1 + H ω) ^ p ∂μ) ≤
      ((2 : ℝ≥0∞) ^ p * (1 + ∫⁻ ω, H ω ^ p ∂μ)) := by
    refine (lintegral_mono hsum).trans_eq ?_
    have hm : Measurable (fun ω => (1 : ℝ≥0∞) + H ω ^ p) := measurable_const.add (hH.pow_const _)
    rw [lintegral_const_mul _ hm,
      lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one]
  have hFG (ω : Ω) : (((1 + H ω) * Z ω) ^ (2 : ℕ)) ^ (4 / 3 : ℝ) = F ω * G ω := by
    rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
    norm_num
    exact ENNReal.mul_rpow_of_nonneg _ _ (by norm_num [q])
  have h22 : (2 : ℝ).HolderConjugate 2 := Real.holderConjugate_iff.mpr ⟨by norm_num, by norm_num⟩
  have hFm : Measurable F := (measurable_const.add hH).pow_const q
  have hGm : Measurable G := (hZ.pow_const q)
  have hcs := ENNReal.lintegral_mul_le_Lp_mul_Lq μ h22 hFm.aemeasurable hGm.aemeasurable
  change (∫⁻ ω, F ω * G ω ∂μ) ≤
      (∫⁻ ω, F ω ^ (2 : ℝ) ∂μ) ^ (1 / 2 : ℝ) * (∫⁻ ω, G ω ^ (2 : ℝ) ∂μ) ^ (1 / 2 : ℝ) at hcs
  have hF (ω : Ω) : F ω ^ (2 : ℝ) = (1 + H ω) ^ p := by
    dsimp only [F]
    rw [← ENNReal.rpow_mul]
    norm_num [p, q]
  have hG (ω : Ω) : G ω ^ (2 : ℝ) = Z ω ^ p := by
    dsimp only [G]
    rw [← ENNReal.rpow_mul]
    norm_num [p, q]
  simp_rw [hF, hG] at hcs
  simp_rw [hFG]
  have hB := hcs.trans (mul_le_mul_left (ENNReal.rpow_le_rpow hFB (by norm_num)) _)
  refine (ENNReal.rpow_le_rpow hB (by norm_num)).trans_eq ?_
  rw [← ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : 0 ≤ (1 / 2 : ℝ)), ← ENNReal.rpow_mul]
  norm_num [p]

end SpontaneousStochasticity.Bilinear
