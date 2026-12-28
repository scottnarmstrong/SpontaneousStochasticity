module

public import SpontaneousStochasticity.Deductions.InterfacesCurrents
import SpontaneousStochasticity.CurrentResults.Defects.Physical
import SpontaneousStochasticity.Twoform.Flux
import SpontaneousStochasticity.Fractional.BesselNorm
import SpontaneousStochasticity.Domain.Close.LocalCells
import SpontaneousStochasticity.Domain.Close.GradientTest

/-! # Localizing the physical energy to cells meeting a test field -/

public section

namespace SpontaneousStochasticity.Deductions.Defects

open CurrentResults CurrentResults.Defects Filter Homogenization MeasureTheory TopologicalSpace Yaglom
open scoped Distributions ENNReal Topology

variable {d : ℕ} {γ : ℝ} {G U : Opens (Vec d)}

/-- The molecular energy is counted twice in the physical current. -/
theorem local_energy (hg : 0 < γ ∧ γ ≤ (1 : ℝ) / 32) (k : OmegaReg d γ)
    (M : ℕ+) (hW : triadicCube d M ≤ G) (ν : PosReal)
    (w : H1Function (G : Set (Vec d))) (J : CurrentWithDivergence (triadicCube d M))
    (hJ : ∀ᵐ x ∂volume.restrict (triadicCube d M : Set (Vec d)), J.1.1 x =
      HilbertVec.ofVec (matVecMul (ν.1 • (1 : Mat d) + anchoredStream hg k x) (w.grad x)))
    (N : Set (Vec d)) (hm : MeasurableSet N) (hN : N ⊆ (triadicCube d M : Set (Vec d)))
    (χ : 𝓓(G, ℝ)) (hχ : ∀ x, 0 ≤ χ x) (hone : ∀ x ∈ N, χ x = 1) :
    (energyOn hg k ν (w.restrict (triadicCube d M).isOpen hW) J N).toReal ≤
      2 * ∫ x in (G : Set (Vec d)), χ x * ν.1 * vecNormSq (w.grad x) := by
  let μ := volume.restrict N
  let p := fun x => WithLp.toLp 2 (w.grad x)
  have hp : MemLp p 2 μ := (memHilbertVectorL2_hilbertifyVecField w.grad_memVectorL2).mono_measure
    (Measure.restrict_mono (hN.trans hW) le_rfl)
  have hr : currentResidual hg k (w.restrict (triadicCube d M).isOpen hW) J =ᵐ[μ]
      fun x => ν.1 • p x := by
    filter_upwards [ae_mono (Measure.restrict_mono hN le_rfl) hJ] with x hx
    unfold currentResidual
    rw [hx, Twoform.twoform_matVecMul_viscous]
    change WithLp.toLp 2 (_ + _) - _ = _
    rw [WithLp.toLp_add]
    exact add_sub_cancel_right _ _
  have he : energyOn hg k ν (w.restrict (triadicCube d M).isOpen hW) J N =
      2 * (ENNReal.ofReal ν.1 * eLpNorm p 2 μ ^ 2) := by
    unfold energyOn
    rw [eLpNorm_congr_ae hr, ← Pi.smul_def, eLpNorm_const_smul, Real.enorm_eq_ofReal ν.2.le, mul_pow]
    rw [← mul_assoc, sq (ENNReal.ofReal ν.1), ENNReal.inv_mul_cancel_left
      (ENNReal.ofReal_ne_zero_iff.mpr ν.2) ENNReal.ofReal_ne_top, two_mul]
    rfl
  rw [he, ← Fractional.lintegral_enorm_sq_eq_eLpNorm_sq μ p hp.aestronglyMeasurable,
    ← lintegral_const_mul'' _ (hp.aestronglyMeasurable.enorm.pow_const 2), ENNReal.toReal_mul,
    ENNReal.toReal_ofNat]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  have hi := window_integrable χ ν w
  have hn := ae_of_all (volume.restrict (G : Set (Vec d))) fun x =>
    mul_nonneg (mul_nonneg (hχ x) ν.2.le) (vecNormSq_nonneg (w.grad x))
  rw [integral_eq_lintegral_of_nonneg_ae hn hi.aestronglyMeasurable]
  apply ENNReal.toReal_mono
  · exact (lintegral_ofReal_ne_top_iff_integrable hi.aestronglyMeasurable hn).mpr hi
  refine le_trans ?_ (lintegral_mono' (Measure.restrict_mono (hN.trans hW) le_rfl) (le_refl _))
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_of_forall_mem hm
    hone] with x hx
  simp only [hx, one_mul, ENNReal.ofReal_mul ν.2.le]
  rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
  exact le_of_eq (by rw [show ‖p x‖ ^ 2 = vecNormSq (w.grad x) from HilbertVec.norm_sq_ofVec _])

end SpontaneousStochasticity.Deductions.Defects
