module

public import Mathlib.Analysis.Fourier.LpSpace
import Mathlib.Analysis.Fourier.FourierTransform

/-! # Fourier transform of translations in Lebesgue L² -/

public section

namespace SpontaneousStochasticity.Fractional

open MeasureTheory FourierTransform
open scoped ENNReal FourierTransform SchwartzMap

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

local notation "L²" => Lp (α := E) ℂ 2 volume

/-- The modulation phase corresponding to the translation by `h`. -/
@[expose] noncomputable def translationPhase (h ξ : E) : ℂ :=
  Real.fourierChar (inner ℝ h ξ)

theorem continuous_translationPhase (h : E) : Continuous (translationPhase h) := by
  unfold translationPhase
  simp only [Real.fourierChar_apply]
  fun_prop

theorem norm_translationPhase (h ξ : E) : ‖translationPhase h ξ‖ = 1 :=
  Circle.norm_coe _

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

private theorem memLp_translationPhase (h : E) :
    MemLp (translationPhase h) ∞ volume :=
  memLp_top_of_bound (continuous_translationPhase h).aestronglyMeasurable 1
    (Filter.Eventually.of_forall fun ξ => (norm_translationPhase h ξ).le)

/-- The L² Fourier transform turns translation of the argument into modulation. -/
theorem fourier_translate_ae (h : E) (u : L²) :
    (𝓕 (Lp.compMeasurePreserving (fun x => x + h) (measurePreserving_add_right volume h) u) :
      L²) =ᵐ[volume] fun ξ => translationPhase h ξ * (𝓕 u) ξ := by
  let T : L² →ₗᵢ[ℂ] L² :=
    Lp.compMeasurePreservingₗᵢ ℂ (fun x => x + h) (measurePreserving_add_right volume h)
  let m := memLp_translationPhase h
  let M : L² → L² := fun v => m.toLp _ • v
  have hM : Continuous M := by
    refine AddMonoidHomClass.continuous_of_bound (AddMonoidHom.mk' M (Lp.add_smul (m.toLp _))) ‖m.toLp _‖ ?_
    intro v
    exact Lp.norm_smul_le (m.toLp _) v
  have hEq (v : L²) : 𝓕 (T v) = M (𝓕 v) := by
    refine DenseRange.induction_on (p := fun v : L² => 𝓕 (T v) = M (𝓕 v))
      (SchwartzMap.denseRange_toLpCLM (p := 2) ENNReal.ofNat_ne_top) v ?_ ?_
    · exact isClosed_eq (continuous_fourier.comp T.continuous) (hM.comp continuous_fourier)
    · intro f
      change 𝓕 (T (f.toLp 2)) = M (𝓕 (f.toLp 2))
      have ht : T (f.toLp 2) = (f.compSubConstCLM ℂ (-h)).toLp 2 := by
        apply Lp.ext
        filter_upwards [
          Lp.coeFn_compMeasurePreserving (f.toLp 2) (measurePreserving_add_right volume h),
          (measurePreserving_add_right volume h).quasiMeasurePreserving.ae_eq_comp
            (SchwartzMap.coeFn_toLp f 2),
          SchwartzMap.coeFn_toLp (f.compSubConstCLM ℂ (-h)) 2] with x h₁ h₂ h₃
        exact h₁.trans (h₂.trans (by
          rw [h₃]
          simp only [Function.comp_apply, SchwartzMap.compSubConstCLM_apply, sub_neg_eq_add]))
      rw [ht, SchwartzMap.toLp_fourier_eq, SchwartzMap.toLp_fourier_eq]
      apply Lp.ext
      filter_upwards [SchwartzMap.coeFn_toLp (𝓕 (f.compSubConstCLM ℂ (-h))) 2,
        Lp.coeFn_lpSMul (r := 2) (m.toLp _) ((𝓕 f).toLp 2),
        SchwartzMap.coeFn_toLp (𝓕 f) 2, m.coeFn_toLp] with ξ h₁ h₂ h₃ h₄
      rw [h₁, h₂]
      change _ = (m.toLp _) ξ * ((𝓕 f).toLp 2) ξ
      rw [h₃, h₄, SchwartzMap.fourier_coe, SchwartzMap.fourier_coe]
      have hfun : (⇑(f.compSubConstCLM ℂ (-h))) = f ∘ (fun x => x + h) := by
        ext x
        simp only [SchwartzMap.compSubConstCLM_apply, sub_neg_eq_add, Function.comp_apply]
      rw [hfun]
      exact congrFun (VectorFourier.fourierIntegral_comp_add_right Real.fourierChar
        volume (innerₗ E) (⇑f) h) ξ
  change (𝓕 (T u) : L²) =ᵐ[volume] _
  rw [hEq]
  filter_upwards [Lp.coeFn_lpSMul (r := 2) (m.toLp _) (𝓕 u), m.coeFn_toLp] with ξ h₁ h₂
  rw [h₁]
  change (m.toLp _) ξ * (𝓕 u) ξ = _
  rw [h₂]

end SpontaneousStochasticity.Fractional
