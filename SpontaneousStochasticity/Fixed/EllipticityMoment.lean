module

public import SpontaneousStochasticity.CoarseObservables.Multiscale
public import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Homogenization.Book.Ch02.Theorems.MultiscaleEllipticity.Localization

/-! # The change of ellipticity index for the sixteenth moment -/

public section

namespace SpontaneousStochasticity.Fixed

open Homogenization (TriadicCube)
open Homogenization.Book.Ch02 MeasureTheory CoarseObservables
open scoped ENNReal

/-- The order on the two relative ellipticity gauges. -/
theorem fixed_relativeEllipticity_quarter_le {d : ℕ} [NeZero d]
    (Q : TriadicCube d) (a : TriadicCoeffFamily d) (s : {s : ℝ // 0 < s}) :
    0 ≤ relativeCoarseEllipticity Q a (1 / 4) s ∧
      relativeCoarseEllipticity Q a (1 / 4) s ≤ relativeCoarseEllipticity Q a (1 / 32) s := by
  have hq : (MultiscaleExponent.finite 1).IsAdmissible := by
    change 1 ≤ (1 : ℝ)
    exact le_rfl
  have ht : (0 : ℝ) < 1 / 32 := by norm_num
  have hs : (0 : ℝ) < 1 / 4 := by norm_num
  have hts : (1 / 32 : ℝ) < 1 / 4 := by norm_num
  unfold relativeCoarseEllipticity
  constructor
  · exact add_nonneg
      (mul_nonneg (inv_nonneg.mpr s.2.le) (LambdaSq_pos Q a hs hq).le)
      (mul_nonneg s.2.le (inv_nonneg.mpr (lambdaSq_pos Q a hs hq).le))
  · exact add_le_add
      (mul_le_mul_of_nonneg_left (LambdaSq_antitone Q a ht hts hq) (inv_nonneg.mpr s.2.le))
      (mul_le_mul_of_nonneg_left (inv_anti₀ (lambdaSq_pos Q a ht hq) (lambdaSq_mono Q a ht hts hq))
        s.2.le)

/-- Convert the defect proposition's order-16 (L^{16}) bound at index
(1/32) to the integrable moment at index (1/4). -/
theorem fixed_ellipticity_moment_of_thirtySecond {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) {d : ℕ} [NeZero d] (Q : TriadicCube d) (a : Ω → TriadicCoeffFamily d)
    (s : {s : ℝ // 0 < s}) (C : ℝ)
    (hM : AEStronglyMeasurable (fun ω => relativeCoarseEllipticity Q (a ω) (1 / 4) s) μ)
    (hbound : eLpNorm (fun ω => relativeCoarseEllipticity Q (a ω) (1 / 32) s) 16 μ ≤ ENNReal.ofReal C) :
    let Y := fun ω => relativeCoarseEllipticity Q (a ω) (1 / 4) s ^ (16 : ℕ)
    Integrable Y μ ∧ ∫ ω, Y ω ∂μ ≤ (ENNReal.ofReal C).toReal ^ (16 : ℕ) := by
  intro Y
  let Z := fun ω => relativeCoarseEllipticity Q (a ω) (1 / 4) s
  have hZ (ω : Ω) : 0 ≤ Z ω := (fixed_relativeEllipticity_quarter_le Q (a ω) s).1
  have hN : eLpNorm Z 16 μ ≤ ENNReal.ofReal C :=
    (eLpNorm_mono_real hM (fun ω => by
      rw [Real.norm_of_nonneg (hZ ω)]
      exact (fixed_relativeEllipticity_quarter_le Q (a ω) s).2)).trans hbound
  have hLp : MemLp Z 16 μ := hN.trans_lt ENNReal.ofReal_lt_top
  have hp : (16 : ℝ≥0∞) = ((16 : ℕ) : ℝ≥0∞) := by norm_num
  have hI : Integrable Y μ := by
    rw [hp] at hLp
    simpa only [Real.norm_of_nonneg (hZ _)] using hLp.integrable_norm_pow (by decide)
  have he : eLpNorm Y 1 μ = eLpNorm Z 16 μ ^ (16 : ℕ) := by
    have hh := eLpNorm_norm_rpow (p := (1 : ℝ≥0∞)) Z hM (q := (16 : ℝ)) (by norm_num)
    have h16 : ENNReal.ofReal 16 = 16 := by norm_num
    have hpZ : eLpNorm Z 16 μ ^ (16 : ℝ) = eLpNorm Z 16 μ ^ (16 : ℕ) :=
      ENNReal.rpow_natCast _ 16
    change eLpNorm (fun ω => Z ω ^ (16 : ℕ)) 1 μ = eLpNorm Z 16 μ ^ (16 : ℕ)
    simpa only [Real.norm_of_nonneg (hZ _), ← Real.rpow_natCast, Nat.cast_ofNat,
      one_mul, h16, hpZ] using hh
  have hY (ω : Ω) : 0 ≤ Y ω := pow_nonneg (hZ ω) _
  refine ⟨hI, ?_⟩
  have hInt : ENNReal.ofReal (∫ ω, Y ω ∂μ) = eLpNorm Y 1 μ := by
    rw [ofReal_integral_eq_lintegral_ofReal hI (Filter.Eventually.of_forall hY),
      eLpNorm_one_eq_lintegral_enorm hI.aestronglyMeasurable]
    apply lintegral_congr
    intro ω
    rw [Real.enorm_eq_ofReal_abs, abs_of_nonneg (hY ω)]
  have h := ENNReal.toReal_mono (by finiteness) (hInt.trans_le
    (he.trans_le (pow_le_pow_left' hN 16)))
  rwa [ENNReal.toReal_ofReal (integral_nonneg hY), ENNReal.toReal_pow] at h

end SpontaneousStochasticity.Fixed
