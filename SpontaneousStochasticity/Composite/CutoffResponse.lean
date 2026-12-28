module

public import SpontaneousStochasticity.Composite.CutoffDefectMoments
public import Algsuperdiff.Section3.Observable.CutoffResponseJ
import SpontaneousStochasticity.Tiling.MatchedResponse
import SpontaneousStochasticity.Tiling.Defect
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Algsuperdiff.Section3.Cutoff.CoefficientFamily
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! # The mean response at the cutoff from the squared defect -/

public section

namespace SpontaneousStochasticity.Composite

open Algsuperdiff.Section3 Homogenization Homogenization.Book.Ch02 MeasureTheory
open SpontaneousStochasticity.CoarseObservables
open scoped ENNReal

/-- The expected matched unit response at the cutoff is of order γ.
The integral is taken on the ABK cutoff sample law for the supplied shell law. -/
theorem cutoff_mean_response (d : ℕ) (cstar : ℝ) (hcstar : 0 < cstar) :
    ∃ C γ₀ : ℝ, 0 < C ∧ 0 < γ₀ ∧ 8 * γ₀ ≤ 1 / 512 ∧
      ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
        ∀ (P : ProbabilityMeasure (ShellSequence d)) (hP : ShellLaw d γ cstar P)
          (m : ℤ) (ν : {v : ℝ // 0 < v}) (e : Vec d), vecNormSq e = 1 →
          let M := cutoffABKModel P hP ν
          let J := Observable.cutoffResponseJ M m m e
          let μ := (Cutoff.cutoffSampleLaw M).toMeasure
          Integrable J μ ∧ ∫ ω, J ω ∂μ ≤ C * γ := by
  obtain ⟨c, C, g, hc, hC, hg, hg₁, hdef⟩ := cutoff_own_scale_defect_moments d cstar hcstar
  let B := C * (1 + c⁻¹)
  have hB : 0 < B := by dsimp only [B]; positivity
  refine ⟨B, g, hB, hg, hg₁, ?_⟩
  intro γ hγ hγg P hP m ν e he M J μ
  let : NeZero d := ⟨by have := M.shellPrefix.dimension; omega⟩
  let S := Annealed.sigmaBar M m
  let Q := originCube d m
  let a := Cutoff.coefficientCutoffTriadicCoeffFamily M m
  let t : {x : ℝ // 0 < x} := ⟨1 / 128, by norm_num⟩
  let X := Observable.cutoffHomogenizationError M m t
  have heX : X =ᵐ[μ] fun ω =>
      HomogenizationErrorOnCube Q t.1 .infinity (.finite 2) (a ω) (scalarMatrix S.1) :=
    Observable.cutoffHomogenizationError_ae_eq_homogenizationErrorOnCube M m t
  have hjm : Measurable J := Observable.measurable_cutoffResponseJ M m m e
  have hbound : ∀ᵐ ω ∂μ, ‖J ω‖ ≤ (X ω) ^ 2 := by
    filter_upwards [heX, Observable.ae_forall_cutoffResponseJ_eq_literal M m m,
      Observable.ae_forall_cutoffResponseJ_nonneg M m m] with ω hx hj hj₀
    rw [Real.norm_eq_abs, abs_of_nonneg (hj₀ e), hx]
    have hD := Tiling.tiling_matched_response_le_cubeDefect Q (a ω) S e he
    have hE := Tiling.cubeDefect_le_multiscale_sq Q (a ω) S t.2
    have hJ : J ω = responseJ (cubeDomain Q) ((a ω).coeffOn Q)
        ((Real.sqrt S.1)⁻¹ • e) (Real.sqrt S.1 • e) := by
      change Observable.cutoffResponseJ M m m e ω = _
      rw [hj e, Homogenization.Internal.Ch02.book_responseJ_eq_ResponseJ]
      exact responseJ_cubeSet_eq_openCubeSet_of_triadicCube Q _ _ _
    exact hJ.trans_le (hD.trans hE)
  have hexp : Real.exp (-c / γ) ≤ γ / c := by
    rw [neg_div, Real.exp_neg]
    nth_rw 2 [← inv_div]
    rw [inv_le_inv₀ (Real.exp_pos _) (div_pos hc hγ)]
    have h := Real.add_one_le_exp (c / γ)
    linarith only [h]
  have hX : eLpNorm (fun ω => (X ω) ^ 2) 1 μ ≤ ENNReal.ofReal (B * γ) := by
    have h := hdef γ hγ hγg P hP m ν (1 / 128) 1 (by norm_num) (by norm_num) le_rfl
    simp only [one_mul, one_pow, ENNReal.ofReal_one] at h
    refine h.trans (ENNReal.ofReal_le_ofReal ?_)
    calc
      _ ≤ C * (γ + γ / c) := mul_le_mul_of_nonneg_left (add_le_add_right hexp γ) hC.le
      _ = _ := by dsimp only [B]; ring
  have hJ : eLpNorm J 1 μ ≤ ENNReal.ofReal (B * γ) :=
    (eLpNorm_mono_ae_real hjm.aestronglyMeasurable hbound).trans hX
  have hmem : MemLp J 1 μ := memLp_iff.mpr (hJ.trans_lt ENNReal.ofReal_lt_top)
  have hint : Integrable J μ := (memLp_one_iff_integrable).mp hmem
  have hnorm := ENNReal.toReal_mono ENNReal.ofReal_ne_top hJ
  rw [ENNReal.toReal_ofReal (mul_nonneg hB.le hγ.le), toReal_eLpNorm] at hnorm
  refine ⟨hint, (le_abs_self _).trans ?_⟩
  rw [← Real.norm_eq_abs]
  exact (norm_integral_le_integral_norm J).trans
    ((lpNorm_one_eq_integral_norm hint.aestronglyMeasurable).symm.trans_le hnorm)

end SpontaneousStochasticity.Composite
