module

public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
public import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousFunctions
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! # Density of the Fourier characters in L² of a finite measure

Fourier uniqueness for positive measures applies to the positive and negative
parts of an integrable density. Taking real and imaginary parts then gives
uniqueness for complex densities and density of their character tests.
-/

public section

namespace SpontaneousStochasticity.TranslationSpectral

open MeasureTheory Set BoundedContinuousFunction
open scoped ENNReal ComplexInnerProductSpace ComplexConjugate

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [CompleteSpace E] [SecondCountableTopology E]
  {μ : Measure E}

omit [BorelSpace E] [CompleteSpace E] [SecondCountableTopology E] in
private theorem charFun_withDensity_ofReal {f : E → ℝ} (hf : Integrable f μ) (t : E) :
    charFun (μ.withDensity fun x => ENNReal.ofReal (f x)) t =
      ∫ x, ((max (f x) 0 : ℝ) : ℂ) * innerProbChar t x ∂μ := by
  rw [charFun_eq_integral_innerProbChar,
    integral_withDensity_eq_integral_toReal_smul₀ hf.aemeasurable.ennreal_ofReal
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal', Complex.real_smul]

omit [CompleteSpace E] [SecondCountableTopology E] in
private theorem integrable_ofReal_part_test (t : E) {f : E → ℝ} (hf : Integrable f μ) :
    Integrable (fun x => ((max (f x) 0 : ℝ) : ℂ) * innerProbChar t x) μ := by
  refine hf.norm.mono ?_ (ae_of_all _ fun x => ?_)
  · exact ((Complex.continuous_ofReal.comp_aestronglyMeasurable
      ((hf.aemeasurable.max aemeasurable_const).aestronglyMeasurable)).mul
        (innerProbChar t).continuous.aestronglyMeasurable)
  · rw [norm_mul, innerProbChar_apply, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
      norm_norm, Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
    exact max_le (le_abs_self _) (abs_nonneg _)

private theorem ae_zero_of_real_character_tests {f : E → ℝ} (hf : Integrable f μ)
    (ht : ∀ t, (∫ x, (f x : ℂ) * innerProbChar t x ∂μ) = 0) : f =ᵐ[μ] 0 := by
  let μp := μ.withDensity fun x => ENNReal.ofReal (f x)
  let μm := μ.withDensity fun x => ENNReal.ofReal (-f x)
  have hfin {g : E → ℝ} (hg : Integrable g μ) :
      IsFiniteMeasure (μ.withDensity fun x => ENNReal.ofReal (g x)) := by
    refine isFiniteMeasure_withDensity (ne_of_lt (lt_of_le_of_lt ?_ hg.hasFiniteIntegral))
    exact lintegral_mono fun x => by
      rw [Real.enorm_eq_ofReal_abs]
      exact ENNReal.ofReal_le_ofReal (le_abs_self _)
  have : IsFiniteMeasure μp := hfin hf
  have : IsFiniteMeasure μm := hfin hf.neg
  have he : μp = μm := by
    apply Measure.ext_of_charFun
    funext t
    change charFun (μ.withDensity fun x => ENNReal.ofReal (f x)) t =
      charFun (μ.withDensity fun x => ENNReal.ofReal ((-f) x)) t
    rw [charFun_withDensity_ofReal hf, charFun_withDensity_ofReal hf.neg, ← sub_eq_zero,
      ← integral_sub (integrable_ofReal_part_test t hf) (integrable_ofReal_part_test t hf.neg)]
    rw [← ht t]
    apply integral_congr_ae
    exact ae_of_all _ fun x => by
      dsimp only [Pi.neg_apply, Pi.sub_apply]
      rw [← sub_mul, ← Complex.ofReal_sub, max_zero_sub_eq_self]
  have hs : μp ⟂ₘ μm := by
    let g := hf.aemeasurable.mk f
    have hg : f =ᵐ[μ] g := hf.aemeasurable.ae_eq_mk
    have e₁ : μp = μ.withDensity (fun x => ENNReal.ofReal (g x)) :=
      withDensity_congr_ae (hg.mono fun _ hx => congrArg ENNReal.ofReal hx)
    have e₂ : μm = μ.withDensity (fun x => ENNReal.ofReal (-g x)) :=
      withDensity_congr_ae (hg.mono fun _ hx => congrArg (fun r : ℝ => ENNReal.ofReal (-r)) hx)
    rw [e₁, e₂]
    exact withDensity_ofReal_mutuallySingular hf.aemeasurable.measurable_mk
  rw [← he] at hs
  have hp : μp = 0 := by
    obtain ⟨s, _, h₁, h₂⟩ := hs
    rw [← Measure.measure_univ_eq_zero, ← union_compl_self s]
    exact measure_union_null h₁ h₂
  have hm : μm = 0 := he.symm.trans hp
  have hp' := (withDensity_eq_zero_iff hf.aemeasurable.ennreal_ofReal).mp hp
  have hm' := (withDensity_eq_zero_iff hf.neg.aemeasurable.ennreal_ofReal).mp hm
  filter_upwards [hp', hm'] with x hx hy
  exact le_antisymm (ENNReal.ofReal_eq_zero.mp hx) (neg_nonpos.mp (ENNReal.ofReal_eq_zero.mp hy))

/-- The characters distinguish integrable complex densities with respect to a measure. -/
theorem ae_zero_of_shell_character_tests {f : E → ℂ} (hf : Integrable f μ)
    (ht : ∀ t, (∫ x, f x * innerProbChar t x ∂μ) = 0) : f =ᵐ[μ] 0 := by
  have htc (t : E) : (∫ x, conj (f x) * innerProbChar t x ∂μ) = 0 := by
    have h := congrArg (starRingEnd ℂ) (ht (-t))
    rw [← integral_conj, map_zero] at h
    rw [← h]
    apply integral_congr_ae
    exact ae_of_all _ fun x => by
      change conj (f x) * innerProbChar t x = conj (f x * innerProbChar (-t) x)
      rw [map_mul, innerProbChar_apply, innerProbChar_apply, inner_neg_right,
        ← Complex.exp_conj, map_mul, Complex.ofReal_neg, map_neg, Complex.conj_ofReal, Complex.conj_I]
      ring_nf
  have hi (g : E → ℂ) (hg : Integrable g μ) (t : E) :
      Integrable (fun x => g x * innerProbChar t x) μ := by
    refine hg.norm.mono (hg.aestronglyMeasurable.mul
      (innerProbChar t).continuous.aestronglyMeasurable) (ae_of_all _ fun x => ?_)
    rw [norm_mul, innerProbChar_apply, Complex.norm_exp_ofReal_mul_I, mul_one, norm_norm]
  have hconj : Integrable (fun x => conj (f x)) μ := by
    refine hf.mono (Complex.continuous_conj.comp_aestronglyMeasurable hf.aestronglyMeasurable) ?_
    exact ae_of_all _ fun x => by rw [Complex.norm_conj]
  have hR : (fun x => (f x).re) =ᵐ[μ] 0 := by
    apply ae_zero_of_real_character_tests hf.re
    intro t
    calc
      (∫ x, ((f x).re : ℂ) * innerProbChar t x ∂μ) =
          (2 : ℂ)⁻¹ * ∫ x, f x * innerProbChar t x + conj (f x) * innerProbChar t x ∂μ := by
        rw [← integral_const_mul]
        apply integral_congr_ae
        exact ae_of_all _ fun x => by
          dsimp only
          rw [← add_mul, Complex.add_conj]
          push_cast
          ring
      _ = 0 := by rw [integral_add (hi f hf t) (hi _ hconj t), ht, htc, zero_add, mul_zero]
  have hI : (fun x => (f x).im) =ᵐ[μ] 0 := by
    apply ae_zero_of_real_character_tests hf.im
    intro t
    calc
      (∫ x, ((f x).im : ℂ) * innerProbChar t x ∂μ) =
          (2 * Complex.I)⁻¹ *
            ∫ x, f x * innerProbChar t x - conj (f x) * innerProbChar t x ∂μ := by
        rw [← integral_const_mul]
        apply integral_congr_ae
        exact ae_of_all _ fun x => by
          dsimp only
          rw [← sub_mul, Complex.sub_conj]
          push_cast
          field_simp [Complex.I_ne_zero]
      _ = 0 := by rw [integral_sub (hi f hf t) (hi _ hconj t), ht, htc, sub_zero, mul_zero]
  filter_upwards [hR, hI] with x hx hy
  exact Complex.ext hx hy

/-- A character as a vector in L² of a finite measure. -/
noncomputable def shellCharacterLp (μ : Measure E) [IsFiniteMeasure μ] (t : E) :
    Lp ℂ 2 μ :=
  BoundedContinuousFunction.toLp 2 μ ℂ (innerProbChar t)

omit [CompleteSpace E] [SecondCountableTopology E] in
theorem ae_shellCharacterLp (μ : Measure E) [IsFiniteMeasure μ] (t : E) :
    (shellCharacterLp μ t : E → ℂ) =ᵐ[μ] innerProbChar t :=
  BoundedContinuousFunction.coeFn_toLp 2 μ ℂ (innerProbChar t)

omit [MeasurableSpace E] [BorelSpace E] [CompleteSpace E] [SecondCountableTopology E] in
private theorem innerProbChar_neg (t x : E) :
    conj (innerProbChar t x) = innerProbChar (-t) x := by
  simp only [innerProbChar_apply, ← Complex.exp_conj, map_mul, inner_neg_right,
    Complex.conj_ofReal, Complex.conj_I, mul_neg, Complex.ofReal_neg, neg_mul]

/-- The linear combinations of characters have dense range in L² of any finite measure. -/
theorem denseRange_shellCharacters (μ : Measure E) [IsFiniteMeasure μ] :
    DenseRange (Finsupp.linearCombination ℂ (shellCharacterLp μ)) := by
  let V := (Finsupp.linearCombination ℂ (shellCharacterLp μ)).range
  change Dense (V : Set (Lp ℂ 2 μ))
  rw [Submodule.dense_iff_topologicalClosure_eq_top]
  have : CompleteSpace V.topologicalClosure := V.isClosed_topologicalClosure.completeSpace_coe
  rw [← Submodule.orthogonal_eq_bot_iff, Submodule.orthogonal_closure]
  apply (Submodule.eq_bot_iff _).mpr
  intro f hf
  have ht (t : E) : ⟪shellCharacterLp μ (-t), f⟫ = 0 := by
    apply V.inner_right_of_mem_orthogonal _ hf
    exact ⟨Finsupp.single (-t) 1, by rw [Finsupp.linearCombination_single, one_smul]⟩
  apply Lp.ext
  refine (ae_zero_of_shell_character_tests
    (memLp_one_iff_integrable.mp ((Lp.memLp f).mono_exponent one_le_two)) ?_).trans
    (Lp.coeFn_zero ℂ 2 μ).symm
  intro t
  rw [← ht t, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [ae_shellCharacterLp μ (-t)] with x hx
  rw [RCLike.inner_apply, hx, innerProbChar_neg, neg_neg]

end SpontaneousStochasticity.TranslationSpectral
