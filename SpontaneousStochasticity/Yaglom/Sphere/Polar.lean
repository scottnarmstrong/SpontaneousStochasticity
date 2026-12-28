module

public import SpontaneousStochasticity.Yaglom.Sphere.Measure

/-! # Polar integration on positive-dimensional Euclidean space -/

public section

open MeasureTheory Set
open scoped ENNReal

namespace SpontaneousStochasticity.Yaglom.Sphere

/-- Polar disintegration of an integrable function, with unnormalized angular measure. -/
theorem integral_volume_polar {d : ℕ} (hd : 1 ≤ d) {f : E d → ℝ} (hf : Integrable f) :
    ∫ y, f y = ∫ t in Ioi (0 : ℝ), t ^ (d - 1) *
      (∫ e : S d, f (t • e.1) ∂(volume : Measure (E d)).toSphere) := by
  let : Nontrivial (E d) := Module.nontrivial_of_finrank_pos (R := ℝ)
    (by simpa only [finrank_euclideanSpace_fin] using (Nat.succ_le_iff.mp hd))
  let H := homeomorphUnitSphereProd (E d)
  let ν := (volume : Measure (E d)).toSphere
  let ρ := Measure.volumeIoiPow (d - 1)
  let g : S d × Ioi (0 : ℝ) → ℝ := fun p ↦ f (p.2.1 • p.1.1)
  have hmp : MeasurePreserving H ((volume : Measure (E d)).comap Subtype.val) (ν.prod ρ) := by
    simpa only [finrank_euclideanSpace_fin] using
      (volume : Measure (E d)).measurePreserving_homeomorphUnitSphereProd
  have hg : Integrable g (ν.prod ρ) := by
    apply (hmp.integrable_comp_emb H.measurableEmbedding).mp
    have hgcomp : g ∘ H = fun y : ({(0 : E d)}ᶜ : Set (E d)) ↦ f y.1 := by
      funext y
      change f (H.symm (H y)).1 = f y.1
      rw [H.symm_apply_apply]
    rw [hgcomp]
    exact (integrableOn_iff_comap_subtypeVal (measurableSet_singleton _).compl).mp
      hf.integrableOn
  calc
    ∫ y, f y = ∫ y : ({(0 : E d)}ᶜ : Set (E d)), f y.1 ∂volume.comap Subtype.val := by
      rw [integral_subtype_comap (measurableSet_singleton _).compl, restrict_compl_singleton]
    _ = ∫ p, g p ∂ν.prod ρ := by
      rw [← hmp.integral_comp H.measurableEmbedding g]
      apply integral_congr_ae
      filter_upwards with y
      change f y.1 = f (H.symm (H y)).1
      rw [H.symm_apply_apply]
    _ = ∫ t : Ioi (0 : ℝ), (∫ e : S d, f (t.1 • e.1) ∂ν) ∂ρ :=
      integral_prod_symm g hg
    _ = _ := by
      change ∫ t : Ioi (0 : ℝ), (∫ e : S d, f (t.1 • e.1) ∂ν) ∂
        (Measure.volumeIoiPow (d - 1)) = _
      simp only [Measure.volumeIoiPow, ENNReal.ofReal]
      rw [integral_withDensity_eq_integral_smul
          (measurable_subtype_coe.pow_const _).real_toNNReal,
        integral_subtype_comap measurableSet_Ioi
          (fun t ↦ Real.toNNReal (t ^ (d - 1)) • (∫ e : S d, f (t • e.1) ∂ν))]
      apply setIntegral_congr_fun measurableSet_Ioi
      intro t ht
      dsimp
      rw [NNReal.smul_def, Real.coe_toNNReal _ (pow_nonneg ht.out.le _), smul_eq_mul]

end SpontaneousStochasticity.Yaglom.Sphere
