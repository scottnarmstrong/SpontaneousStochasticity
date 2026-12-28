module

public import SpontaneousStochasticity.Riesz.ComplexScalarOperator
public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import SpontaneousStochasticity.Riesz.AngularAveraging

/-! # Exact Lᵖ norm bounds for the complexification of real scalar operators -/

public section

namespace SpontaneousStochasticity.Riesz

open MeasureTheory
open scoped ENNReal

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

private theorem memLp_rieszRealPart {p : ℝ≥0∞}
    (G : Lp ℂ 2 μ) (hG : MemLp (⇑G) p μ) :
    MemLp (⇑(Complex.reCLM.compLpL 2 μ G)) p μ :=
  (Complex.reCLM.comp_memLp' hG).ae_eq (Complex.reCLM.coeFn_compLpL G).symm

private theorem complexScalarOperator_memLp (T : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ)
    {p : ℝ≥0∞} (hT : ∀ F : Lp ℝ 2 μ, MemLp (⇑F) p μ → MemLp (⇑(T F)) p μ)
    (F : Lp ℂ 2 μ) (hF : MemLp (⇑F) p μ) :
    MemLp (⇑(rieszComplexScalarOperator T F)) p μ := by
  let R := Complex.reCLM.compLpL 2 μ
  let J := Complex.imCLM.compLpL 2 μ
  have hre : MemLp (⇑(T (R F))) p μ := hT _ (memLp_rieszRealPart F hF)
  have him : MemLp (⇑(T (J F))) p μ :=
    hT _ ((Complex.imCLM.comp_memLp' hF).ae_eq (Complex.imCLM.coeFn_compLpL F).symm)
  have hsum : MemLp (fun x => (T (R F) x : ℂ) + Complex.I * (T (J F) x : ℂ)) p μ :=
    (hre.ofReal : MemLp (fun x => (T (R F) x : ℂ)) p μ).add (him.ofReal.const_mul Complex.I)
  exact hsum.ae_eq (ae_rieszComplexScalarOperator T F).symm

private theorem ae_rieszRealPart_smul (t : ℂ) (F : Lp ℂ 2 μ) :
    (⇑(Complex.reCLM.compLpL 2 μ (t • F))) =ᵐ[μ] fun x => (t * F x).re := by
  filter_upwards [Complex.reCLM.coeFn_compLpL (t • F), Lp.coeFn_smul t F] with x hx h'
  rw [hx, h']
  rfl

private theorem ae_rieszComplexScalarOperator_phase
    (T : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ) (t : ℂ) (F : Lp ℂ 2 μ) :
    (⇑(T (Complex.reCLM.compLpL 2 μ (t • F)))) =ᵐ[μ]
      fun x => (t * rieszComplexScalarOperator T F x).re := by
  have h := ae_rieszComplexScalarOperator T (t • F)
  rw [map_smul] at h
  filter_upwards [h, Lp.coeFn_smul t (rieszComplexScalarOperator T F)] with x hx h'
  rw [h'] at hx
  have he := congrArg Complex.re hx
  simpa only [Pi.smul_apply, smul_eq_mul, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
    Complex.I_re, Complex.I_im, Complex.ofReal_im, zero_mul, mul_zero, sub_zero, add_zero]
    using he.symm

/-- The real scalar bound passes to the complexification with the same
constant by applying it to every rotated real part and averaging on the circle. -/
theorem rieszComplexScalarOperator_memLp_lpNorm_le [SFinite μ]
    (T : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ) {p M : ℝ} (hp : 0 < p) (hM : 0 ≤ M)
    (hT : ∀ F : Lp ℝ 2 μ, MemLp (⇑F) (ENNReal.ofReal p) μ →
      MemLp (⇑(T F)) (ENNReal.ofReal p) μ ∧
        lpNorm (⇑(T F)) (ENNReal.ofReal p) μ ≤ M * lpNorm (⇑F) (ENNReal.ofReal p) μ)
    (F : Lp ℂ 2 μ) (hF : MemLp (⇑F) (ENNReal.ofReal p) μ) :
    MemLp (⇑(rieszComplexScalarOperator T F)) (ENNReal.ofReal p) μ ∧
      lpNorm (⇑(rieszComplexScalarOperator T F)) (ENNReal.ofReal p) μ ≤
        M * lpNorm (⇑F) (ENNReal.ofReal p) μ := by
  let S := rieszComplexScalarOperator T
  have hSF : MemLp (⇑(S F)) (ENNReal.ofReal p) μ :=
    complexScalarOperator_memLp T (fun G hG => (hT G hG).1) F hF
  refine ⟨hSF, riesz_lpNorm_le_of_circle_realPart hp hM hF hSF fun t => ?_⟩
  let G := (t : ℂ) • F
  have hG : MemLp (⇑G) (ENNReal.ofReal p) μ :=
    (hF.const_smul (t : ℂ)).ae_eq (Lp.coeFn_smul (t : ℂ) F).symm
  have h := (hT _ (memLp_rieszRealPart G hG)).2
  rwa [← toReal_eLpNorm, ← toReal_eLpNorm, eLpNorm_congr_ae (ae_rieszRealPart_smul (t : ℂ) F),
    eLpNorm_congr_ae (ae_rieszComplexScalarOperator_phase T (t : ℂ) F)] at h

/-- An Lᵖ bound for the complexification restricts to real inputs. -/
theorem riesz_lpNorm_le_of_complexScalarOperator
    (T : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ) {p M : ℝ} (F : Lp ℝ 2 μ)
    (h : lpNorm (⇑(rieszComplexScalarOperator T (Complex.ofRealCLM.compLpL 2 μ F)))
        (ENNReal.ofReal p) μ ≤ M * lpNorm (⇑(Complex.ofRealCLM.compLpL 2 μ F)) (ENNReal.ofReal p) μ) :
    lpNorm (⇑(T F)) (ENNReal.ofReal p) μ ≤ M * lpNorm (⇑F) (ENNReal.ofReal p) μ := by
  have he (f : Lp ℝ 2 μ) : eLpNorm (fun x => (f x : ℂ)) (ENNReal.ofReal p) μ =
      eLpNorm (⇑f) (ENNReal.ofReal p) μ :=
    eLpNorm_congr_norm_ae (Complex.continuous_ofReal.comp_aestronglyMeasurable
      (Lp.aestronglyMeasurable f)) (Lp.aestronglyMeasurable f)
      (Filter.Eventually.of_forall fun x => Complex.norm_real _)
  have hf : (⇑(Complex.ofRealCLM.compLpL 2 μ F)) =ᵐ[μ] fun x => (F x : ℂ) :=
    Complex.ofRealCLM.coeFn_compLpL F
  rwa [← toReal_eLpNorm, ← toReal_eLpNorm, eLpNorm_congr_ae (ae_rieszComplexScalarOperator_ofReal T F),
    eLpNorm_congr_ae hf, he, he] at h

end SpontaneousStochasticity.Riesz
