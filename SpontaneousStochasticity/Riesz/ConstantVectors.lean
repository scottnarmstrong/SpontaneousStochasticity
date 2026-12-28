module

public import SpontaneousStochasticity.Riesz.SpatialGradientEntry
public import SpontaneousStochasticity.Riesz.RealCoordinates
public import SpontaneousStochasticity.TranslationSpectral.ShellResolution
import Mathlib.MeasureTheory.Integral.Prod
import SpontaneousStochasticity.Riesz.SpatialGradientEntry
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import SpontaneousStochasticity.Riesz.CenteredBoxFrequency
import SpontaneousStochasticity.Shell.Actions

/-! # Expectations, constant functions and normalized limits for vector fields on the shells -/

public section

namespace SpontaneousStochasticity.Riesz

open MeasureTheory Homogenization EuclideanProjection TranslationSpectral Filter
open Algsuperdiff.Frozen.Assumptions
open scoped ENNReal RealInnerProductSpace Topology

variable {d : ℕ} {gamma cstar : ℝ} {P : ProbabilityMeasure (ShellSequence d)}

private theorem exists_unit_perp (hd : 2 ≤ d) (v : EuclideanSpace ℝ (Fin d)) :
    ∃ n : EuclideanSpace ℝ (Fin d), ‖n‖ = 1 ∧ ⟪n, v⟫ = 0 := by
  let i : Fin d := ⟨0, by omega⟩
  let j : Fin d := ⟨1, by omega⟩
  have hij : i ≠ j := by intro h; exact Nat.zero_ne_one (congrArg Fin.val h)
  let e (i : Fin d) : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single i 1
  have he (k : Fin d) : ⟪e k, v⟫ = v k := by
    simp [e, EuclideanSpace.inner_single_left]
  by_cases hi : v i = 0
  · exact ⟨e i, by simp [e], (he i).trans hi⟩
  · let w := v j • e i - v i • e j
    have hw : w ≠ 0 := by
      intro h
      have hh := congrArg (fun x : EuclideanSpace ℝ (Fin d) => x j) h
      change (v j • e i - v i • e j) j = 0 at hh
      simp only [PiLp.sub_apply, PiLp.smul_apply, e, PiLp.single_apply, hij.symm, ite_false,
        ite_true, smul_eq_mul, mul_zero, mul_one, zero_sub, neg_eq_zero] at hh
      exact hi hh
    have hp : ⟪w, v⟫ = 0 := by
      simp only [w, inner_sub_left, real_inner_smul_left, he, mul_comm (v j) (v i), sub_self]
    refine ⟨‖w‖⁻¹ • w, ?_, ?_⟩
    · rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr hw)]
    · rw [real_inner_smul_left, hp, mul_zero]

private theorem tendsto_volume_normalized_smul_zero
    {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    {ι : Type*} {l : Filter ι} {V : ι → ℝ} {f : ι → H}
    (hf : Tendsto (fun k => ‖f k‖ ^ 2 / V k) l (𝓝 0)) :
    Tendsto (fun k => (Real.sqrt (V k))⁻¹ • f k) l (𝓝 0) := by
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  have h (k : ι) : ‖(Real.sqrt (V k))⁻¹ • f k‖ = Real.sqrt (‖f k‖ ^ 2 / V k) := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)),
      Real.sqrt_div (sq_nonneg _), Real.sqrt_sq (norm_nonneg _), div_eq_mul_inv, mul_comm]
  simpa only [Function.comp_def, Real.sqrt_zero, h] using
    (Real.continuous_sqrt.tendsto 0).comp hf

private theorem integral_rieszComplexCoordinate
    (F : Lp (HilbertVec d) 2 P.toMeasure) (i : Fin d) :
    (∫ ω, rieszComplexCoordinate i F ω ∂P.toMeasure) =
      (((∫ ω, F ω ∂P.toMeasure) : HilbertVec d) i : ℂ) := by
  let L : HilbertVec d →L[ℝ] ℂ :=
    Complex.ofRealCLM.comp (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin d => ℝ) i)
  have hF : Integrable (⇑F) P.toMeasure := (Lp.memLp F).integrable (by norm_num)
  rw [integral_congr_ae (ae_rieszComplexCoordinate i F)]
  exact L.integral_comp_comm hF

private theorem shell_const_eq_smul_one (a : ℂ) :
    Lp.const (2 : ℝ≥0∞) P.toMeasure a = a • Lp.const 2 P.toMeasure (1 : ℂ) := by
  apply Lp.ext
  filter_upwards [Lp.coeFn_const (p := 2) (μ := P.toMeasure) (c := a),
    Lp.coeFn_smul a (Lp.const 2 P.toMeasure (1 : ℂ)),
    Lp.coeFn_const (p := 2) (μ := P.toMeasure) (c := (1 : ℂ))] with ω h₁ h₂ h₃
  rw [h₁, h₂, Pi.smul_apply, h₃, smul_eq_mul, Function.const_apply, Function.const_apply, mul_one]

private theorem shellEuclideanTranslation_const_one (hP : ShellLaw d gamma cstar P)
    (x : EuclideanSpace ℝ (Fin d)) :
    shellEuclideanTranslation hP x (Lp.const 2 P.toMeasure (1 : ℂ)) =
      Lp.const 2 P.toMeasure (1 : ℂ) := by
  let u := Lp.const 2 P.toMeasure (1 : ℂ)
  have hu : (u : ShellSequence d → ℂ) =ᵐ[P.toMeasure] fun _ => 1 := Lp.coeFn_const 2 _ _
  have hx := (Shell.measurePreserving_translate hP x.ofLp).quasiMeasurePreserving
  exact Lp.ext ((ae_shellTranslation hP x.ofLp u).trans ((hx.ae_eq_comp hu).trans hu.symm))

end SpontaneousStochasticity.Riesz
