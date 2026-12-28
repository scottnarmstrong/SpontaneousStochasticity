module

public import Mathlib.Analysis.Convolution
import SpontaneousStochasticity.Endpoint.Young

/-! # The norm form of Young's inequality for radial averaging -/

public section

namespace SpontaneousStochasticity.Radial

open MeasureTheory MeasureTheory.Measure
open scoped ENNReal Convolution

/-- The L¹–L² Young inequality in the norm convention of the radial
comparison. This applies to Lebesgue and counting measure. -/
theorem radial_young_l1_l2 {G F : Type*} [AddCommGroup G] [MeasurableSpace G]
    [MeasurableAdd₂ G] [MeasurableNeg G] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {μ : Measure G} [SFinite μ] [IsAddRightInvariant μ] [IsAddLeftInvariant μ]
    [IsNegInvariant μ] {a : G → ℝ} {w : G → F}
    (ha : MemLp a 1 μ) (hw : AEStronglyMeasurable w μ) :
    eLpNorm (a ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] w) 2 μ ≤
      eLpNorm a 1 μ * eLpNorm w 2 μ := by
  let A := ha.aestronglyMeasurable.mk a
  let W := hw.mk w
  have hA := ha.aestronglyMeasurable.ae_eq_mk
  have hW := hw.ae_eq_mk
  have ha' : MemLp A 1 μ := MemLp.ae_eq hA ha
  rw [convolution_congr _ hA hW, eLpNorm_congr_ae hA, eLpNorm_congr_ae hW]
  have hAs : StronglyMeasurable A := ha.aestronglyMeasurable.stronglyMeasurable_mk
  have hWs : StronglyMeasurable W := hw.stronglyMeasurable_mk
  have hAtop : (∫⁻ y, ‖A y‖ₑ ∂μ) ≠ ⊤ := by
    rw [← eLpNorm_one_eq_lintegral_enorm hAs.aestronglyMeasurable]
    exact ha'.eLpNorm_lt_top.ne
  have h := Endpoint.lintegral_convolution_enorm_sq_le hAs hWs hAtop
  have hconv := AEStronglyMeasurable.convolution (μ := μ) (ContinuousLinearMap.lsmul ℝ ℝ)
    hAs.aestronglyMeasurable hWs.aestronglyMeasurable
  have hroot := ENNReal.rpow_le_rpow h (by norm_num : 0 ≤ (1 / 2 : ℝ))
  simp only [← ENNReal.rpow_natCast] at hroot
  norm_num only [Nat.cast_ofNat] at hroot
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : 0 ≤ (1 / 2 : ℝ)),
    ← ENNReal.rpow_mul, show (2 : ℝ) * (1 / 2) = 1 by norm_num, ENNReal.rpow_one] at hroot
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num) hconv,
    eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num) hWs.aestronglyMeasurable,
    eLpNorm_one_eq_lintegral_enorm hAs.aestronglyMeasurable, ENNReal.toReal_ofNat]
  exact hroot

end SpontaneousStochasticity.Radial
