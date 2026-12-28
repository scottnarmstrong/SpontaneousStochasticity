module

public import SpontaneousStochasticity.Yaglom.Sphere.Defs

/-! # Mass and orthogonal invariance of the direction measure -/

public section

open MeasureTheory Metric Set
open scoped ENNReal Pointwise

namespace SpontaneousStochasticity.Yaglom.Sphere

variable {d : ℕ}

/-- The unnormalized sphere mass is positive and finite in positive dimension. -/
theorem sphere_mass (hd : 1 ≤ d) :
    0 < (volume : Measure (E d)).toSphere univ ∧
      (volume : Measure (E d)).toSphere univ < ∞ := by
  refine ⟨?_, measure_lt_top _ _⟩
  rw [Measure.toSphere_apply_univ, finrank_euclideanSpace_fin]
  exact ENNReal.mul_pos (Nat.cast_pos.mpr hd).ne' (measure_ball_pos _ _ zero_lt_one).ne'

/-- The normalized direction measure has mass one in positive dimension. -/
theorem dirMeasure_isProbabilityMeasure (hd : 1 ≤ d) :
    IsProbabilityMeasure (dirMeasure d) := by
  refine ⟨?_⟩
  rw [dirMeasure, Measure.smul_apply, smul_eq_mul]
  exact ENNReal.inv_mul_cancel (sphere_mass hd).1.ne' (sphere_mass hd).2.ne

/-- A ball of positive radius has positive real Lebesgue mass. -/
theorem ball_volume_pos (d : ℕ) {r : ℝ} (hr : 0 < r) :
    0 < (volume : Measure (E d)).real (ball 0 r) :=
  ENNReal.toReal_pos (measure_ball_pos _ _ hr).ne' measure_ball_lt_top.ne

/-- Lebesgue volume of a centered ball scales as the dimension-th power. -/
theorem ball_volume_scaling (d : ℕ) {r : ℝ} (hr : 0 < r) :
    (volume : Measure (E d)).real (ball 0 r) =
      r ^ d * (volume : Measure (E d)).real (ball 0 1) := by
  rw [MeasureTheory.measureReal_def, Measure.addHaar_ball_of_pos _ _ hr,
    finrank_euclideanSpace_fin, ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg hr.le _)]
  rfl

/-- The underlying vector of a direction has norm one. -/
theorem norm_direction (e : S d) : ‖e.1‖ = 1 :=
  mem_sphere_zero_iff_norm.mp e.2

/-- Restrict an orthogonal transformation to the unit sphere. -/
@[expose] noncomputable def sphereIsometry (f : E d ≃ₗᵢ[ℝ] E d) : S d ≃ₜ S d :=
  f.toHomeomorph.subtype fun x ↦ by
    change x ∈ S d ↔ f x ∈ S d
    simp only [S, mem_sphere_zero_iff_norm, f.norm_map]

private theorem preimage_sphere_cone (f : E d ≃ₗᵢ[ℝ] E d) (s : Set (S d)) :
    f ⁻¹' (Ioo (0 : ℝ) 1 • (Subtype.val '' s)) =
      Ioo (0 : ℝ) 1 • (Subtype.val '' (sphereIsometry f ⁻¹' s)) := by
  ext x
  constructor
  · intro hx
    rcases (Set.mem_smul.mp hx) with ⟨t, ht, _, ⟨e, he, rfl⟩, h⟩
    let e' : S d := (sphereIsometry f).symm e
    have he' : sphereIsometry f e' ∈ s := by simpa [e'] using he
    refine Set.mem_smul.mpr ⟨t, ht, e'.1, ⟨e', he', rfl⟩, f.injective ?_⟩
    have heq : f e'.1 = e.1 := congrArg Subtype.val ((sphereIsometry f).apply_symm_apply e)
    rw [map_smul, heq]
    exact h
  · intro hx
    rcases (Set.mem_smul.mp hx) with ⟨t, ht, _, ⟨e, he, rfl⟩, rfl⟩
    exact Set.mem_smul.mpr ⟨t, ht, f e.1, ⟨sphereIsometry f e, he, rfl⟩, (map_smul f t e.1).symm⟩

private theorem measurePreserving_toSphere_isometry (f : E d ≃ₗᵢ[ℝ] E d) :
    MeasurePreserving (sphereIsometry f) (volume : Measure (E d)).toSphere
      (volume : Measure (E d)).toSphere := by
  let h := sphereIsometry f
  refine ⟨h.measurable, Measure.ext fun s hs ↦ ?_⟩
  rw [Measure.map_apply h.measurable hs, Measure.toSphere_apply' _ (h.measurable hs),
    Measure.toSphere_apply' _ hs, ← preimage_sphere_cone f s]
  congr 1
  have hmap := f.toHomeomorph.measurableEmbedding.map_apply (volume : Measure (E d))
    (Ioo (0 : ℝ) 1 • (Subtype.val '' s))
  change Measure.map f volume _ = _ at hmap
  rw [f.measurePreserving.map_eq] at hmap
  exact hmap.symm

/-- Orthogonal transformations preserve normalized direction measure. -/
theorem measurePreserving_dirMeasure_isometry (f : E d ≃ₗᵢ[ℝ] E d) :
    MeasurePreserving (sphereIsometry f) (dirMeasure d) (dirMeasure d) := by
  have h := measurePreserving_toSphere_isometry f
  exact ⟨h.measurable, by rw [dirMeasure, Measure.map_smul _ h.measurable.aemeasurable, h.map_eq]⟩

/-- Change variables by an orthogonal transformation in a direction integral. -/
theorem integral_dirMeasure_isometry (f : E d ≃ₗᵢ[ℝ] E d) (a : S d → ℝ) :
    ∫ e, a (sphereIsometry f e) ∂dirMeasure d = ∫ e, a e ∂dirMeasure d :=
  (measurePreserving_dirMeasure_isometry f).integral_comp
    (sphereIsometry f).measurableEmbedding a

/-- The antipodal map preserves normalized direction measure. -/
theorem measurePreserving_dirMeasure_neg :
    MeasurePreserving (fun e : S d ↦ (⟨-e.1, by
      rw [mem_sphere_zero_iff_norm, norm_neg, norm_direction]⟩ : S d))
      (dirMeasure d) (dirMeasure d) :=
  measurePreserving_dirMeasure_isometry (LinearIsometryEquiv.neg ℝ)

/-- Antipodal substitution for any real-valued direction integrand. -/
theorem integral_dirMeasure_neg (a : S d → ℝ) :
    ∫ e, a ⟨-e.1, by rw [mem_sphere_zero_iff_norm, norm_neg, norm_direction]⟩ ∂dirMeasure d =
      ∫ e, a e ∂dirMeasure d :=
  integral_dirMeasure_isometry (LinearIsometryEquiv.neg ℝ) a

end SpontaneousStochasticity.Yaglom.Sphere
