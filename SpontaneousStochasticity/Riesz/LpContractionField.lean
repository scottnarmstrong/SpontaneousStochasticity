module

public import Mathlib.MeasureTheory.Function.LpSpace.Basic
import Mathlib.MeasureTheory.Function.StronglyMeasurable.Lemmas

/-! # Pointwise contraction fields acting on L² -/

public section

namespace SpontaneousStochasticity.Riesz

open MeasureTheory
open scoped ENNReal

variable {X E F : Type*} [MeasurableSpace X] {μ : Measure X}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]

variable (A : X → E →L[ℝ] F) (hA : AEStronglyMeasurable A μ)
  (hbound : ∀ x e, ‖A x e‖ ≤ ‖e‖)

include hA in
private theorem measurable_contractionField {g : X → E} (hg : AEStronglyMeasurable g μ) :
    AEStronglyMeasurable (fun x => A x (g x)) μ :=
  (ContinuousLinearMap.apply ℝ F |>.flip).continuous₂.comp_aestronglyMeasurable₂ hA hg

include hA hbound

/-- The pointwise action of an almost everywhere strongly measurable
contraction field preserves every Lᵖ. -/
theorem memLp_rieszContractionField {p : ℝ≥0∞} {g : X → E} (hg : MemLp g p μ) :
    MemLp (fun x => A x (g x)) p μ :=
  hg.of_le (measurable_contractionField A hA hg.aestronglyMeasurable)
    (Filter.Eventually.of_forall fun x => hbound x (g x))

/-- The pointwise action of a contraction field is contractive in the Lᵖ seminorm. -/
theorem eLpNorm_rieszContractionField_le {p : ℝ≥0∞} {g : X → E}
    (hg : AEStronglyMeasurable g μ) :
    eLpNorm (fun x => A x (g x)) p μ ≤ eLpNorm g p μ :=
  eLpNorm_mono_ae (measurable_contractionField A hA hg)
    (Filter.Eventually.of_forall fun x => hbound x (g x))

private noncomputable def rieszContractionFieldLinear : Lp E 2 μ →ₗ[ℝ] Lp F 2 μ where
  toFun g := (memLp_rieszContractionField A hA hbound (Lp.memLp g)).toLp _
  map_add' f g := by
    rw [← MemLp.toLp_add]
    apply MemLp.toLp_congr
    filter_upwards [Lp.coeFn_add f g] with x hx
    rw [hx, Pi.add_apply, Pi.add_apply, map_add]
  map_smul' c f := by
    rw [← MemLp.toLp_const_smul]
    apply MemLp.toLp_congr
    filter_upwards [Lp.coeFn_smul c f] with x hx
    rw [hx, Pi.smul_apply, Pi.smul_apply, map_smul]
    rfl

/-- Lift an almost everywhere strongly measurable field of linear
contractions to a continuous linear map on L². -/
noncomputable def rieszContractionField : Lp E 2 μ →L[ℝ] Lp F 2 μ :=
  (rieszContractionFieldLinear A hA hbound).mkContinuous 1 fun f => by
    rw [one_mul, Lp.norm_def, Lp.norm_def]
    apply ENNReal.toReal_mono (Lp.memLp f).eLpNorm_ne_top
    exact (eLpNorm_congr_ae (memLp_rieszContractionField A hA hbound (Lp.memLp f)).coeFn_toLp).le.trans
      (eLpNorm_rieszContractionField_le A hA hbound (Lp.aestronglyMeasurable f))

theorem ae_rieszContractionField (f : Lp E 2 μ) :
    (⇑(rieszContractionField A hA hbound f)) =ᵐ[μ] fun x => A x (f x) :=
  (memLp_rieszContractionField A hA hbound (Lp.memLp f)).coeFn_toLp

/-- The lifted contraction preserves the same pointwise norm bound at every
other exponent where the input has an Lᵖ representative. -/
theorem memLp_eLpNorm_rieszContractionField_le {p : ℝ≥0∞} (g : Lp E 2 μ)
    (hg : MemLp (⇑g) p μ) :
    MemLp (⇑(rieszContractionField A hA hbound g)) p μ ∧
      eLpNorm (⇑(rieszContractionField A hA hbound g)) p μ ≤ eLpNorm (⇑g) p μ := by
  refine ⟨(memLp_rieszContractionField A hA hbound hg).ae_eq
    (ae_rieszContractionField A hA hbound g).symm, ?_⟩
  rw [eLpNorm_congr_ae (ae_rieszContractionField A hA hbound g)]
  exact eLpNorm_rieszContractionField_le A hA hbound hg.aestronglyMeasurable

end SpontaneousStochasticity.Riesz
