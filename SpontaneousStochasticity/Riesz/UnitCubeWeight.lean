module

public import SpontaneousStochasticity.Riesz.UnitCube
public import SpontaneousStochasticity.Riesz.WindowErrorIdentity
import Mathlib.MeasureTheory.Integral.Prod

/-! # The Fourier weight of the unit cube -/

public section

namespace SpontaneousStochasticity.Riesz

open MeasureTheory TranslationSpectral
open scoped ENNReal FourierTransform

variable {d : ℕ}

private abbrev E (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-- The squared Fourier transform of the indicator of the unit cube. -/
@[expose] noncomputable def rieszUnitCubeWeight (d : ℕ) : EuclideanSpace ℝ (Fin d) → ℝ :=
  fun w => ‖𝓕 ((rieszUnitCube d).indicator (fun _ => (1 : ℂ))) w‖ ^ 2

private theorem integrable_fourierWeight_indicator {s : Set (E d)} (hs : MeasurableSet s)
    (hfin : volume s ≠ ∞) :
    Integrable (fun w => ‖𝓕 (s.indicator (fun _ => (1 : ℂ))) w‖ ^ 2) := by
  let χ := s.indicator (fun _ => (1 : ℂ))
  have h₁ : Integrable χ := memLp_one_iff_integrable.mp
    (memLp_indicator_const 1 hs _ (Or.inr hfin))
  have h₂ : MemLp χ 2 volume := memLp_indicator_const 2 hs _ (Or.inr hfin)
  have he := ae_fourier_memLp_two_of_integrable h₁ h₂
  have hm := (memLp_congr_ae he).mp (Lp.memLp (𝓕 (h₂.toLp χ)))
  exact (memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable).mp hm

theorem integrable_rieszUnitCubeWeight (d : ℕ) : Integrable (rieszUnitCubeWeight d) :=
  integrable_fourierWeight_indicator (measurableSet_rieszUnitCube d)
    (by rw [volume_rieszUnitCube]; exact ENNReal.one_ne_top)

private theorem measurable_fourierWeight_indicator {s : Set (E d)} (hs : MeasurableSet s)
    (hfin : volume s ≠ ∞) :
    Measurable (fun w => ‖𝓕 (s.indicator (fun _ => (1 : ℂ))) w‖ ^ 2) := by
  have h : Integrable (s.indicator (fun _ => (1 : ℂ))) :=
    memLp_one_iff_integrable.mp (memLp_indicator_const 1 hs _ (Or.inr hfin))
  exact ((VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar continuous_inner h).norm.pow
    2).measurable

theorem measurable_rieszUnitCubeWeight (d : ℕ) : Measurable (rieszUnitCubeWeight d) :=
  measurable_fourierWeight_indicator (measurableSet_rieszUnitCube d)
    (by rw [volume_rieszUnitCube]; exact ENNReal.one_ne_top)

private theorem integrable_windowErrorIntegrand (μ : Measure (E d)) [IsFiniteMeasure μ]
    {s : Set (E d)} (hs : MeasurableSet s) (hfin : volume s ≠ ∞)
    {a b : E d → ℂ} (ha : Measurable a) (hb : Measurable b)
    {A B : ℝ} (hA : ∀ x, ‖a x‖ ≤ A) (hB : ∀ x, ‖b x‖ ≤ B) :
    Integrable (fun z : E d × E d => ‖(b z.1 - a z.2) *
      𝓕 (s.indicator (fun _ => (1 : ℂ))) (z.1 - (2 * Real.pi)⁻¹ • z.2)‖ ^ 2)
      (volume.prod μ) := by
  let W (w : E d) := ‖𝓕 (s.indicator (fun _ => (1 : ℂ))) w‖ ^ 2
  have hW := integrable_fourierWeight_indicator hs hfin
  have hWm := measurable_fourierWeight_indicator hs hfin
  let V (z : E d × E d) := W (z.1 - (2 * Real.pi)⁻¹ • z.2)
  have hc : Continuous (fun z : E d × E d => z.1 - (2 * Real.pi)⁻¹ • z.2) := by
    fun_prop
  have hV : Measurable V := hWm.comp hc.measurable
  have hVi : Integrable V (volume.prod μ) := by
    refine (integrable_prod_iff' hV.aestronglyMeasurable).2 ⟨?_, ?_⟩
    · refine ae_of_all _ fun ξ => ?_
      change Integrable (fun w => W (w - (2 * Real.pi)⁻¹ • ξ)) volume
      simp only [sub_eq_add_neg]
      exact (measurePreserving_add_right volume (-((2 * Real.pi)⁻¹ • ξ)))
        |>.integrable_comp_of_integrable hW
    · have he (ξ : E d) : (∫ w, ‖V (w, ξ)‖) = ∫ w, ‖W w‖ := by
        change (∫ w, ‖W (w - (2 * Real.pi)⁻¹ • ξ)‖) = _
        simpa only [sub_eq_add_neg] using integral_add_right_eq_self (fun w => ‖W w‖)
          (-((2 * Real.pi)⁻¹ • ξ))
      simp_rw [he]
      exact integrable_const _
  refine (hVi.const_mul ((B + A) ^ 2)).mono ?_ ?_
  · simp_rw [norm_mul, mul_pow]
    have hm : Measurable (fun z : E d × E d => b z.1 - a z.2) :=
      (hb.comp measurable_fst).sub (ha.comp measurable_snd)
    exact ((hm.norm.pow_const 2).mul hV).aestronglyMeasurable
  · refine ae_of_all _ fun z => ?_
    have h : ‖b z.1 - a z.2‖ ≤ B + A :=
      (norm_sub_le _ _).trans (add_le_add (hB _) (hA _))
    have hVz : 0 ≤ V z := sq_nonneg _
    rw [norm_mul, mul_pow, Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _)),
      Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) hVz)]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) h _) hVz

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

end SpontaneousStochasticity.Riesz
