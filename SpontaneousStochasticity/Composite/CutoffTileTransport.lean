module

public import SpontaneousStochasticity.Composite.CutoffDefectMoments
public import Algsuperdiff.Section3.Cutoff.CoefficientFamily
public import Algsuperdiff.Section3.Provider.BadEvents.TranslationCovariance
public import Homogenization.Book.Ch02.HomogenizationError
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp

/-! # Transport of cutoff tile defects to translated samples -/

public section

namespace SpontaneousStochasticity.Composite

open Algsuperdiff.Section3 Homogenization Homogenization.Book.Ch02 MeasureTheory
open Algsuperdiff.Section3.Provider.BadEvents
open SpontaneousStochasticity.CoarseObservables
open scoped ENNReal

/-- The defect on a triadic tile at the cutoff scale agrees almost surely
with the centered observable evaluated at the shifted sample. -/
theorem cutoff_tile_defect_ae_eq {d : ℕ} [NeZero d] (M : ABKModel d)
    (Q : TriadicCube d) (s : {s : ℝ // 0 < s}) :
    let a := Cutoff.coefficientCutoffTriadicCoeffFamily M Q.scale
    let T := Cutoff.translateCutoffSample (triadicCubeShift Q)
    (fun ω => HomogenizationErrorOnCube Q s.1 .infinity (.finite 2) (a ω)
        (scalarMatrix (Annealed.sigmaBar M Q.scale : ℝ))) =ᵐ[(Cutoff.cutoffSampleLaw M).toMeasure]
      (Observable.cutoffHomogenizationError M Q.scale s ∘ T) := by
  intro a T
  have hT : MeasurePreserving T (Cutoff.cutoffSampleLaw M).toMeasure
      (Cutoff.cutoffSampleLaw M).toMeasure :=
    ⟨Cutoff.measurable_translateCutoffSample _, Cutoff.map_translateCutoffSample_cutoffSampleLaw M _⟩
  have hc := Observable.cutoffHomogenizationError_ae_eq_homogenizationErrorOnCube M Q.scale s
  filter_upwards [hT.quasiMeasurePreserving.ae hc] with ω hw
  change _ = Observable.cutoffHomogenizationError M Q.scale s (T ω)
  rw [hw]
  exact homogenizationErrorOnCube_translateCutoffSample M Q.scale Q s.1 .infinity (.finite 2)
    (scalarMatrix (Annealed.sigmaBar M Q.scale : ℝ)) ω

/-- At every fixed moment order the cutoff-scale defect has size √γ.
This consequence of the squared-defect estimate uses the probability law
to pass from order 2p to order p. -/
theorem cutoff_own_scale_defect_norm (d : ℕ) (cstar : ℝ) (hcstar : 0 < cstar) :
    ∃ γ₀ : ℝ, 0 < γ₀ ∧ 8 * γ₀ ≤ 1 / 512 ∧
      ∀ p : ℝ, 1 ≤ p → ∃ C : ℝ, 0 < C ∧
        ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
          ∀ (P : ProbabilityMeasure (ShellSequence d)) (hP : ShellLaw d γ cstar P)
            (m : ℤ) (ν : {v : ℝ // 0 < v}) (s : ℝ) (hs : 1 / 512 ≤ s), s ≤ 1 →
            let M := cutoffABKModel P hP ν
            let X := Observable.cutoffHomogenizationError M m
              ⟨s, lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1 / 512) hs⟩
            eLpNorm X (ENNReal.ofReal p) (Cutoff.cutoffSampleLaw M).toMeasure ≤
              ENNReal.ofReal (C * Real.sqrt γ) := by
  obtain ⟨c, C, g, hc, hC, hg, hg₁, hdef⟩ := cutoff_own_scale_defect_moments d cstar hcstar
  refine ⟨g, hg, hg₁, ?_⟩
  intro p hp
  let B := C * (p + p ^ 4 / c)
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have hB : 0 < B := by dsimp only [B]; positivity
  refine ⟨Real.sqrt B, Real.sqrt_pos.2 hB, ?_⟩
  intro γ hγ hγg P hP m ν s hs hs₁ M X
  let μ := (Cutoff.cutoffSampleLaw M).toMeasure
  have hA := hdef γ hγ hγg P hP m ν s p hs hs₁ hp
  have hexp : Real.exp (-c / γ) ≤ γ / c := by
    rw [neg_div, Real.exp_neg]
    nth_rw 2 [← inv_div]
    rw [inv_le_inv₀ (Real.exp_pos _) (div_pos hc hγ)]
    have h := Real.add_one_le_exp (c / γ)
    linarith only [h]
  have hX : eLpNorm (fun ω => (X ω) ^ 2) (ENNReal.ofReal p) μ ≤ ENNReal.ofReal (B * γ) := by
    refine hA.trans (ENNReal.ofReal_le_ofReal ?_)
    calc
      _ ≤ C * (p * γ + p ^ 4 * (γ / c)) :=
        mul_le_mul_of_nonneg_left (add_le_add_right
          (mul_le_mul_of_nonneg_left hexp (pow_nonneg hp0.le _)) _) hC.le
      _ = _ := by dsimp only [B]; ring
  have hx := Observable.measurable_cutoffHomogenizationError M m
    ⟨s, lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1 / 512) hs⟩
  have hx₀ (ω : Cutoff.CutoffSample d) : 0 ≤ X ω :=
    Observable.cutoffHomogenizationError_nonneg M m _ ω
  have hq := eLpNorm_norm_rpow (μ := μ) (p := ENNReal.ofReal p) X hx.aestronglyMeasurable
    (by norm_num : (0 : ℝ) < 2)
  simp_rw [Real.norm_eq_abs, abs_of_nonneg (hx₀ _), Real.rpow_two, ENNReal.rpow_two] at hq
  rw [← ENNReal.ofReal_mul hp0.le] at hq
  rw [hq, ← Real.sq_sqrt (mul_nonneg hB.le hγ.le),
    ENNReal.ofReal_pow (Real.sqrt_nonneg _), ← ENNReal.rpow_two, ← ENNReal.rpow_two, ENNReal.rpow_le_rpow_iff (by norm_num : (0 : ℝ) < 2)] at hX
  rw [← Real.sqrt_mul hB.le]
  have hpq : p ≤ p * 2 := by linarith only [hp]
  exact (eLpNorm_le_eLpNorm_of_exponent_le (ENNReal.ofReal_le_ofReal hpq)).trans hX

end SpontaneousStochasticity.Composite
