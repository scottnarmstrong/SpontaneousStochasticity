module

public import SpontaneousStochasticity.UniformRates.Transport.Bounds
import SpontaneousStochasticity.Scale.WeakTransport
import Homogenization.Sobolev.H1.Translation
import Homogenization.Sobolev.Foundations.CoerciveH1Dilation
import Mathlib.MeasureTheory.Constructions.Polish.Basic

/-! # Cancellation of the Jacobian in the two operator estimates -/

public section

namespace SpontaneousStochasticity.UniformRates.Transport

open Homogenization MeasureTheory Set
open DivergenceFormProcess.Form ZeroTraceSobolev
open scoped ENNReal Pointwise

variable {d : ℕ} {Q U : Set (Vec d)} {φ : Vec d → Vec d} {J : ℝ}

section
variable (hφ : MeasurableEmbedding φ) (hJ : 0 < J)
  (hm : Measure.map φ (volume.restrict U) = ENNReal.ofReal J • volume.restrict Q)

include hφ hm in
private theorem pull_mem (f : ScalarL2 Q) :
    MemLp (f ∘ φ) 2 (volume.restrict U) := by
  apply MemLp.comp_of_map _ hφ.measurable.aemeasurable
  rw [hm]
  exact (Lp.memLp f).smul_measure ENNReal.ofReal_ne_top

include hφ hJ hm in
private theorem pull_norm (f : ScalarL2 Q) (g : ScalarL2 U)
    (he : g =ᵐ[volume.restrict U] f ∘ φ) :
    ‖g‖ = J ^ (1 / (2 : ℝ)) * ‖f‖ := by
  have ha : AEStronglyMeasurable f ((volume.restrict U).map φ) := by
    rw [hm]
    exact (Lp.aestronglyMeasurable f).smul_measure _
  rw [Lp.norm_def, Lp.norm_def, eLpNorm_congr_ae he,
    ← eLpNorm_map_measure ha hφ.measurable.aemeasurable, hm,
    eLpNorm_smul_measure_of_ne_zero_of_ne_top (by norm_num) (by norm_num),
    smul_eq_mul, ENNReal.toReal_mul, ← ENNReal.toReal_rpow, ENNReal.toReal_ofReal hJ.le]
  norm_num

include hφ hJ hm in
private theorem pull_ae (P : Vec d → Prop) :
    (∀ᵐ x ∂volume.restrict Q, P x) ↔ ∀ᵐ y ∂volume.restrict U, P (φ y) := by
  rw [← hφ.ae_map_iff, hm, Measure.ae_ennreal_smul_measure_iff (ENNReal.ofReal_pos.mpr hJ).ne']

include hφ hJ hm in
/-- If the pulled-back output equals a positive multiple of the
operator applied to the pulled-back input, only that multiple enters
the norm estimate. The two L² norms acquire the same volume factor. -/
theorem Bounds.pullback {T : ScalarL2 Q →L[ℝ] ScalarL2 Q}
    {S : ScalarL2 U →L[ℝ] ScalarL2 U} {K t : ℝ} (hS : Bounds S K) (ht : 0 < t)
    (he : ∀ (f : ScalarL2 Q) (g : ScalarL2 U), g =ᵐ[volume.restrict U] f ∘ φ →
      (T f) ∘ φ =ᵐ[volume.restrict U] fun y => t * S g y) :
    Bounds T (t * K) where
  pos := mul_pos ht hS.pos
  l2 f := by
    let g := (pull_mem hφ hm f).toLp _
    have hg : g =ᵐ[volume.restrict U] f ∘ φ := (pull_mem hφ hm f).coeFn_toLp
    have hout : (t • S g) =ᵐ[volume.restrict U] (T f) ∘ φ :=
      (Lp.coeFn_smul t (S g)).trans (he f g hg).symm
    apply le_of_mul_le_mul_left _ (Real.rpow_pos_of_pos hJ (1 / (2 : ℝ)))
    rw [← pull_norm hφ hJ hm _ _ hout, norm_smul, Real.norm_eq_abs, abs_of_pos ht]
    refine (mul_le_mul_of_nonneg_left (hS.l2 g) ht.le).trans_eq ?_
    rw [pull_norm hφ hJ hm _ _ hg]
    ring
  top f D hD hf := by
    let g := (pull_mem hφ hm f).toLp _
    have hg : g =ᵐ[volume.restrict U] f ∘ φ := (pull_mem hφ hm f).coeFn_toLp
    have hb : ∀ᵐ y ∂volume.restrict U, |g y| ≤ D := by
      filter_upwards [hg, (pull_ae hφ hJ hm _).mp hf] with y hy hy'
      rwa [hy]
    apply (pull_ae hφ hJ hm _).mpr
    filter_upwards [he f g hg, hS.top g D hD hb] with y hy h
    change |((T f) ∘ φ) y| ≤ _
    rw [hy, abs_mul, abs_of_pos ht, mul_assoc]
    exact mul_le_mul_of_nonneg_left h ht.le

end

/-- Translation after dilation pushes restricted volume forward
with the inverse Jacobian. -/
theorem affine_map_volume (z c : Vec d) (r : ℝ) {s : ℝ} (hs : 0 < s) :
    Measure.map (fun y : Vec d => z + s • y)
      (volume.restrict (openCube (s⁻¹ • (c - z)) (r / s))) =
        ENNReal.ofReal ((s ^ d)⁻¹) • volume.restrict (openCube c r) := by
  let U := openCube (s⁻¹ • (c - z)) (r / s)
  have ht := measurePreserving_addRight_restrict_translateSet z (s • U)
  have he : (fun y : Vec d => z + s • y) = (fun x : Vec d => x + z) ∘ (s • ·) :=
    funext fun _ => add_comm _ _
  rw [he, ← Measure.map_map ht.measurable (measurable_const_smul s),
    map_smul_volume_restrict hs, Measure.map_smul _ ht.measurable.aemeasurable, ht.map_eq,
    ← Scale.openCube_eq_affine_image z c r hs]

theorem affine_embedding (z : Vec d) {s : ℝ} (hs : 0 < s) :
    MeasurableEmbedding (fun y : Vec d => z + s • y) := by
  apply (continuous_const.add (continuous_const_smul s)).measurableEmbedding
  exact fun _ _ he => smul_right_injective (Vec d) hs.ne' (add_left_cancel he)

end SpontaneousStochasticity.UniformRates.Transport
