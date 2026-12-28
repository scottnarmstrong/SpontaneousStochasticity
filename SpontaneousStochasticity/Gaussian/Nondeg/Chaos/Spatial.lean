module

public import SpontaneousStochasticity.Gaussian.Field.MatrixNoise
public import Mathlib.MeasureTheory.Measure.Count
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

/-!
# Spatial realization of the ordered white-noise coefficients

Apply the inverse of the spatial Hilbert basis separately in each ordered
matrix entry. The result is a scalar L² function for counting measure on the
ordered entries and Lebesgue measure on space.
-/

public section

namespace SpontaneousStochasticity.Gaussian

open Homogenization MeasureTheory
open scoped ENNReal InnerProductSpace lp

/-- Scalar L² on ordered matrix entries and spatial locations. -/
noncomputable abbrev GaussianNoiseSpatialL2 (d : ℕ) :=
  Lp ℝ 2 ((Measure.count : Measure (Fin d × Fin d)).prod (volume : Measure (Vec d)))

variable {d : ℕ}

private noncomputable def chaosCell (u : GaussianNoiseL2 d) (p : Fin d × Fin d) :
    ℓ²(gaussianBasisIndex d, ℝ) :=
  ⟨fun r => u (p.1, p.2, r), by
    refine memℓp_gen (((lp.memℓp u).summable (by norm_num)).comp_injective ?_)
    intro r s h
    exact congrArg (fun z : GaussianNoiseIndex d => z.2.2) h⟩

private noncomputable def chaosCellSpatial (u : GaussianNoiseL2 d) (p : Fin d × Fin d) :
    GaussianSpatialL2 d :=
  (gaussianSpatialBasis d).repr.symm (chaosCell u p)

private theorem measurable_chaosCellSpatial (u : GaussianNoiseL2 d) :
    Measurable (fun z : (Fin d × Fin d) × Vec d => chaosCellSpatial u z.1 z.2) :=
  measurable_from_prod_countable_right fun p => (Lp.stronglyMeasurable (chaosCellSpatial u p)).measurable

private theorem memLp_chaosCellSpatial (u : GaussianNoiseL2 d) :
    MemLp (fun z : (Fin d × Fin d) × Vec d => chaosCellSpatial u z.1 z.2) 2
      ((Measure.count : Measure (Fin d × Fin d)).prod (volume : Measure (Vec d))) := by
  let f := fun z : (Fin d × Fin d) × Vec d => chaosCellSpatial u z.1 z.2
  have hm : Measurable f := measurable_chaosCellSpatial u
  apply (memLp_two_iff_integrable_sq hm.aestronglyMeasurable).2
  apply (integrable_prod_iff (hm.pow_const 2).aestronglyMeasurable).2
  exact ⟨Filter.Eventually.of_forall fun p => (Lp.memLp (chaosCellSpatial u p)).integrable_sq,
    Integrable.of_finite⟩

private noncomputable def chaosSpatial (u : GaussianNoiseL2 d) : GaussianNoiseSpatialL2 d :=
  (memLp_chaosCellSpatial u).toLp _

private theorem ae_chaosSpatial (u : GaussianNoiseL2 d) :
    chaosSpatial u =ᵐ[(Measure.count : Measure (Fin d × Fin d)).prod (volume : Measure (Vec d))]
      fun z => chaosCellSpatial u z.1 z.2 :=
  (memLp_chaosCellSpatial u).coeFn_toLp

private theorem ae_prod_count_of_forall_ae
    {f g : (Fin d × Fin d) × Vec d → ℝ} (hf : Measurable f) (hg : Measurable g)
    (h : ∀ p : Fin d × Fin d, (fun x => f (p, x)) =ᵐ[volume] fun x => g (p, x)) :
    f =ᵐ[(Measure.count : Measure (Fin d × Fin d)).prod (volume : Measure (Vec d))] g :=
  (Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun hf hg)).2 (Filter.Eventually.of_forall h)

private theorem chaosSpatial_add (u v : GaussianNoiseL2 d) :
    chaosSpatial (u + v) = chaosSpatial u + chaosSpatial v := by
  have h (p : Fin d × Fin d) : chaosCellSpatial (u + v) p = chaosCellSpatial u p + chaosCellSpatial v p := by
    have hc : chaosCell (u + v) p = chaosCell u p + chaosCell v p := by
      ext r
      rfl
    simp only [chaosCellSpatial, hc, map_add]
  have hae := ae_prod_count_of_forall_ae (measurable_chaosCellSpatial (u + v))
    ((measurable_chaosCellSpatial u).add (measurable_chaosCellSpatial v)) fun p => by
      change (fun x => chaosCellSpatial (u + v) p x) =ᵐ[volume]
        fun x => chaosCellSpatial u p x + chaosCellSpatial v p x
      rw [h p]
      exact Lp.coeFn_add _ _
  apply Lp.ext
  filter_upwards [ae_chaosSpatial (u + v), ae_chaosSpatial u, ae_chaosSpatial v,
    Lp.coeFn_add (chaosSpatial u) (chaosSpatial v), hae] with z h1 h2 h3 h4 h5
  rw [h1, h4, Pi.add_apply, h2, h3]
  exact h5

private theorem chaosSpatial_smul (c : ℝ) (u : GaussianNoiseL2 d) :
    chaosSpatial (c • u) = c • chaosSpatial u := by
  have h (p : Fin d × Fin d) : chaosCellSpatial (c • u) p = c • chaosCellSpatial u p := by
    have hc : chaosCell (c • u) p = c • chaosCell u p := by
      ext r
      rfl
    simp only [chaosCellSpatial, hc, map_smul]
  have hae := ae_prod_count_of_forall_ae (measurable_chaosCellSpatial (c • u))
    ((measurable_chaosCellSpatial u).const_smul c) fun p => by
      change (fun x => chaosCellSpatial (c • u) p x) =ᵐ[volume] fun x => c • chaosCellSpatial u p x
      rw [h p]
      exact Lp.coeFn_smul c _
  apply Lp.ext
  filter_upwards [ae_chaosSpatial (c • u), ae_chaosSpatial u,
    Lp.coeFn_smul c (chaosSpatial u), hae] with z h1 h2 h3 h4
  rw [h1, h3, Pi.smul_apply, h2]
  exact h4

private theorem inner_chaosSpatial (u v : GaussianNoiseL2 d) :
    ⟪chaosSpatial u, chaosSpatial v⟫_ℝ = ⟪u, v⟫_ℝ := by
  have h₁ : Integrable (fun z : (Fin d × Fin d) × Vec d =>
      ⟪chaosCellSpatial u z.1 z.2, chaosCellSpatial v z.1 z.2⟫_ℝ)
      ((Measure.count : Measure (Fin d × Fin d)).prod (volume : Measure (Vec d))) := by
    refine (L2.integrable_inner (𝕜 := ℝ) (chaosSpatial u) (chaosSpatial v)).congr ?_
    filter_upwards [ae_chaosSpatial u, ae_chaosSpatial v] with z hu hv
    rw [hu, hv]
  calc
    _ = ∫ z : (Fin d × Fin d) × Vec d, ⟪chaosCellSpatial u z.1 z.2, chaosCellSpatial v z.1 z.2⟫_ℝ
        ∂((Measure.count : Measure (Fin d × Fin d)).prod (volume : Measure (Vec d))) := by
      rw [L2.inner_def]
      apply integral_congr_ae
      filter_upwards [ae_chaosSpatial u, ae_chaosSpatial v] with z hu hv
      rw [hu, hv]
    _ = ∑ p : Fin d × Fin d, ⟪chaosCell u p, chaosCell v p⟫_ℝ := by
      rw [integral_prod _ h₁, integral_count]
      apply Finset.sum_congr rfl
      intro p _
      calc
        _ = ⟪chaosCellSpatial u p, chaosCellSpatial v p⟫_ℝ := (L2.inner_def _ _).symm
        _ = _ := (gaussianSpatialBasis d).repr.symm.inner_map_map _ _
    _ = _ := by
      let g := fun r : GaussianNoiseIndex d => ⟪u r, v r⟫_ℝ
      have hs : Summable g := lp.summable_inner u v
      have hrow (i : Fin d) : Summable (fun q => g (i, q)) :=
        hs.comp_injective (fun _ _ h => congrArg Prod.snd h)
      rw [Fintype.sum_prod_type, ← (lp.hasSum_inner u v).tsum_eq, hs.tsum_prod' hrow, tsum_fintype]
      congr 1
      funext i
      rw [(hrow i).tsum_prod' (fun k => (hrow i).comp_injective
        (fun _ _ h => congrArg Prod.snd h)), tsum_fintype]
      exact Finset.sum_congr rfl fun k _ => (lp.hasSum_inner (chaosCell u (i, k)) (chaosCell v (i, k))).tsum_eq.symm

/-- The spatial realization of the ordered coefficients is a linear isometry. -/
noncomputable def gaussianNoiseSpatialIsometry (d : ℕ) :
    GaussianNoiseL2 d →ₗᵢ[ℝ] GaussianNoiseSpatialL2 d where
  toFun := chaosSpatial
  map_add' := chaosSpatial_add
  map_smul' := chaosSpatial_smul
  norm_map' u := by
    change ‖chaosSpatial u‖ = ‖u‖
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, inner_chaosSpatial]

private theorem chaosCellSpatial_entry (i k : Fin d) (f : GaussianSpatialL2 d)
    (p : Fin d × Fin d) :
    chaosCellSpatial (gaussianNoiseEntryTest i k f) p = if p = (i, k) then f else 0 := by
  classical
  apply (gaussianSpatialBasis d).repr.injective
  simp only [chaosCellSpatial, LinearIsometryEquiv.apply_symm_apply]
  ext r
  change gaussianNoiseEntryTest i k f (p.1, p.2, r) = _
  rw [gaussianNoiseEntryTest_apply]
  by_cases h : p = (i, k)
  · subst p
    simp only [true_and, ite_true, ← HilbertBasis.repr_apply_apply]
  · have hh : ¬(p.1 = i ∧ p.2 = k) := fun he => h (Prod.ext he.1 he.2)
    simp only [ite_eq_right h, ite_eq_right hh, map_zero, lp.coeFn_zero, Pi.zero_apply]

/-- Entry-supported coefficients become the corresponding spatial function in that entry. -/
theorem ae_gaussianNoiseSpatialIsometry_entry (i k : Fin d) (f : GaussianSpatialL2 d) :
    gaussianNoiseSpatialIsometry d (gaussianNoiseEntryTest i k f) =ᵐ[
      (Measure.count : Measure (Fin d × Fin d)).prod (volume : Measure (Vec d))]
      fun z => if z.1 = (i, k) then f z.2 else 0 := by
  classical
  refine (ae_chaosSpatial _).trans ?_
  have hm : Measurable (fun z : (Fin d × Fin d) × Vec d => if z.1 = (i, k) then f z.2 else 0) :=
    measurable_from_prod_countable_right fun p => by
      change Measurable (fun x : Vec d => if p = (i, k) then f x else (0 : ℝ))
      by_cases h : p = (i, k)
      · simpa only [ite_eq_left h] using (Lp.stronglyMeasurable f).measurable
      · simp only [ite_eq_right h]
        exact measurable_const
  apply ae_prod_count_of_forall_ae (measurable_chaosCellSpatial _) hm
  intro p
  change (fun x => chaosCellSpatial (gaussianNoiseEntryTest i k f) p x) =ᵐ[volume]
    fun x => if p = (i, k) then f x else 0
  rw [chaosCellSpatial_entry]
  by_cases h : p = (i, k)
  · rw [ite_eq_left h]
    simp only [ite_eq_left h]
    rfl
  · rw [ite_eq_right h]
    simp only [ite_eq_right h]
    exact (Lp.coeFn_zero ℝ 2 (volume : Measure (Vec d))).mono fun x he => he

end SpontaneousStochasticity.Gaussian
