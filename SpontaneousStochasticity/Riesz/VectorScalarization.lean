module

public import SpontaneousStochasticity.Riesz.LpContractionField
public import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.MeasureTheory.Function.StronglyMeasurable.Lemmas

/-! # Real vector L² operators tested in measurable scalar directions -/

public section

namespace SpontaneousStochasticity.Riesz

open MeasureTheory
open scoped ENNReal

variable {X E : Type*} [MeasurableSpace X] {μ : Measure X}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The linear map (a \mapsto a v) at a direction (v). -/
noncomputable abbrev rieszDirectionLift (v : E) : ℝ →L[ℝ] E :=
  ContinuousLinearMap.smulRightL ℝ ℝ E (ContinuousLinearMap.id ℝ ℝ) v

theorem aestronglyMeasurable_rieszDirectionLift {v : X → E} (hv : AEStronglyMeasurable v μ) :
    AEStronglyMeasurable (fun x => rieszDirectionLift (v x)) μ :=
  (ContinuousLinearMap.smulRightL ℝ ℝ E (ContinuousLinearMap.id ℝ ℝ)).continuous
    |>.comp_aestronglyMeasurable hv

omit [MeasurableSpace X] in
theorem norm_rieszDirectionLift_le {v : X → E} (hv : ∀ x, ‖v x‖ ≤ 1) (x : X) (a : ℝ) :
    ‖rieszDirectionLift (v x) a‖ ≤ ‖a‖ := by
  change ‖a • v x‖ ≤ ‖a‖
  rw [norm_smul]
  exact mul_le_of_le_one_right (norm_nonneg _) (hv x)

omit [MeasurableSpace X] in
/-- Testing in a vector direction is a pointwise linear contraction for
directions of norm at most one. -/
theorem norm_rieszDirectionTest_le {w : X → E} (hw : ∀ x, ‖w x‖ ≤ 1) (x : X) (u : E) :
    ‖innerSL ℝ (w x) u‖ ≤ ‖u‖ :=
  (norm_inner_le_norm (w x) u).trans (mul_le_of_le_one_left (norm_nonneg _) (hw x))

/-- The scalar operator (f \mapsto \langle w,T(fv)\rangle). -/
noncomputable def rieszScalarization (T : Lp E 2 μ →L[ℝ] Lp E 2 μ)
    {v w : X → E} (hv : AEStronglyMeasurable v μ) (hw : AEStronglyMeasurable w μ)
    (hv₁ : ∀ x, ‖v x‖ ≤ 1) (hw₁ : ∀ x, ‖w x‖ ≤ 1) :
    Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ :=
  (rieszContractionField (fun x => innerSL ℝ (w x))
    ((innerSL ℝ).continuous.comp_aestronglyMeasurable hw) (norm_rieszDirectionTest_le hw₁)).comp
      (T.comp (rieszContractionField (fun x => rieszDirectionLift (v x))
        (aestronglyMeasurable_rieszDirectionLift hv) (norm_rieszDirectionLift_le hv₁)))

/-- Scalarization preserves a vector operator bound at any fixed exponent. -/
theorem memLp_eLpNorm_rieszScalarization_le (T : Lp E 2 μ →L[ℝ] Lp E 2 μ)
    {v w : X → E} (hv : AEStronglyMeasurable v μ) (hw : AEStronglyMeasurable w μ)
    (hv₁ : ∀ x, ‖v x‖ ≤ 1) (hw₁ : ∀ x, ‖w x‖ ≤ 1) {p C : ℝ≥0∞}
    (hT : ∀ G : Lp E 2 μ, MemLp (⇑G) p μ →
      MemLp (⇑(T G)) p μ ∧ eLpNorm (⇑(T G)) p μ ≤ C * eLpNorm (⇑G) p μ)
    (f : Lp ℝ 2 μ) (hf : MemLp (⇑f) p μ) :
    MemLp (⇑(rieszScalarization T hv hw hv₁ hw₁ f)) p μ ∧
      eLpNorm (⇑(rieszScalarization T hv hw hv₁ hw₁ f)) p μ ≤ C * eLpNorm (⇑f) p μ := by
  obtain ⟨hF, hFn⟩ := memLp_eLpNorm_rieszContractionField_le _
    (aestronglyMeasurable_rieszDirectionLift hv) (norm_rieszDirectionLift_le hv₁) f hf
  obtain ⟨hG, hGn⟩ := hT _ hF
  obtain ⟨hg, hgn⟩ := memLp_eLpNorm_rieszContractionField_le _
    ((innerSL ℝ).continuous.comp_aestronglyMeasurable hw) (norm_rieszDirectionTest_le hw₁) _ hG
  exact ⟨hg, hgn.trans (hGn.trans (mul_le_mul_right hFn _))⟩

private noncomputable def normDirection (u : E) : E := ‖u‖⁻¹ • u

private theorem normDirection_measurable [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E] : Measurable (normDirection (E := E)) :=
  continuous_norm.measurable.inv.smul measurable_id

private theorem normDirection_norm_le (u : E) : ‖normDirection u‖ ≤ 1 := by
  rcases eq_or_ne u 0 with rfl | hu
  · simp [normDirection]
  · rw [normDirection, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hu)]

private theorem norm_smul_normDirection (u : E) : ‖u‖ • normDirection u = u := by
  rcases eq_or_ne u 0 with rfl | hu
  · simp
  · rw [normDirection, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hu), one_smul]

private theorem inner_normDirection (u : E) : inner ℝ (normDirection u) u = ‖u‖ := by
  rcases eq_or_ne u 0 with rfl | hu
  · simp [normDirection]
  · rw [normDirection, real_inner_smul_left, real_inner_self_eq_norm_sq, sq, ← mul_assoc,
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hu), one_mul]

/-- The pointwise polar directions of (F) and (TF) recover the input and
output norms in a single scalarization. -/
theorem exists_rieszScalarization_norm {T : Lp E 2 μ →L[ℝ] Lp E 2 μ}
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {p : ℝ≥0∞} (F : Lp E 2 μ) (hF : MemLp (⇑F) p μ) :
    ∃ (v w : X → E) (hv : AEStronglyMeasurable v μ) (hw : AEStronglyMeasurable w μ)
      (hv₁ : ∀ x, ‖v x‖ ≤ 1) (hw₁ : ∀ x, ‖w x‖ ≤ 1) (f : Lp ℝ 2 μ),
      MemLp (⇑f) p μ ∧
      (⇑f) =ᵐ[μ] (fun x => ‖F x‖) ∧
      (⇑(rieszScalarization T hv hw hv₁ hw₁ f)) =ᵐ[μ] (fun x => ‖T F x‖) := by
  let v (x : X) := normDirection (F x)
  let w (x : X) := normDirection (T F x)
  let hv : AEStronglyMeasurable v μ :=
    (normDirection_measurable.comp_aemeasurable (Lp.aestronglyMeasurable F).aemeasurable).aestronglyMeasurable
  let hw : AEStronglyMeasurable w μ :=
    (normDirection_measurable.comp_aemeasurable (Lp.aestronglyMeasurable (T F)).aemeasurable).aestronglyMeasurable
  let hv₁ (x : X) : ‖v x‖ ≤ 1 := normDirection_norm_le _
  let hw₁ (x : X) : ‖w x‖ ≤ 1 := normDirection_norm_le _
  let f := (Lp.memLp F).norm.toLp fun x => ‖F x‖
  have hf : (⇑f) =ᵐ[μ] fun x => ‖F x‖ := (Lp.memLp F).norm.coeFn_toLp
  refine ⟨v, w, hv, hw, hv₁, hw₁, f, hF.norm.ae_eq hf.symm, hf, ?_⟩
  let L := rieszContractionField (fun x => rieszDirectionLift (v x))
    (aestronglyMeasurable_rieszDirectionLift hv) (norm_rieszDirectionLift_le hv₁)
  have he : L f = F := by
    apply Lp.ext
    filter_upwards [ae_rieszContractionField (fun x => rieszDirectionLift (v x))
      (aestronglyMeasurable_rieszDirectionLift hv) (norm_rieszDirectionLift_le hv₁) f, hf]
      with x h₁ h₂
    rw [h₁, h₂]
    exact norm_smul_normDirection _
  simp only [rieszScalarization, ContinuousLinearMap.comp_apply, ← show L f =
    rieszContractionField (fun x => rieszDirectionLift (v x)) _
      (norm_rieszDirectionLift_le hv₁) f from rfl, he]
  exact (ae_rieszContractionField _ ((innerSL ℝ).continuous.comp_aestronglyMeasurable hw)
    (norm_rieszDirectionTest_le hw₁) (T F)).mono (fun x hx => hx.trans (inner_normDirection _))

end SpontaneousStochasticity.Riesz
