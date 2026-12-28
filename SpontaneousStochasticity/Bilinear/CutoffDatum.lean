module

public import SpontaneousStochasticity.Holdercut.Finite
public import SpontaneousStochasticity.Pairing.Basic
import SpontaneousStochasticity.Perturb.HolderCalculus
import Algsuperdiff.Section4.Provider.ExcessDecay.CoarseMeanComparison
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm

/-! # The oscillation and half-Hölder datum on a subcube -/

public section

namespace SpontaneousStochasticity.Bilinear

open Algsuperdiff.Section4.Support Algsuperdiff.Section4.Provider.ExcessDecay
open Homogenization MeasureTheory Pairing Perturb Set Holdercut
open scoped ENNReal

private theorem bounded_oscillation_le {d : ℕ} {W : Set (Vec d)} (hW : 0 < (volume W).toReal)
    {u : Vec d → ℝ} (hu : MemLp u ∞ (volume.restrict W)) {F : ℝ} (hF : 0 ≤ F)
    (hbound : lpNorm u ∞ (volume.restrict W) ≤ F) :
    Classical.normalizedCubeOscillation W u ≤ F := by
  have hWtop : volume W ≠ ⊤ := by
    intro h
    rw [h, ENNReal.toReal_top] at hW
    exact (lt_irrefl _ hW)
  have hWpos : 0 < volume W := by
    apply pos_of_ne_zero
    intro h
    rw [h, ENNReal.toReal_zero] at hW
    exact (lt_irrefl _ hW)
  let μ := volume.restrict W
  let : IsFiniteMeasure μ := ⟨by rw [Measure.restrict_apply_univ]; exact hWtop.lt_top⟩
  have hu₂ : MemLp u 2 μ := hu.mono_exponent le_top
  have hu₁ : IntegrableOn u W := hu₂.integrable one_le_two
  have hsq : IntegrableOn (fun x => u x ^ 2) W :=
    (memLp_two_iff_integrable_sq hu₂.aestronglyMeasurable).mp hu₂
  have hbound' : ∀ᵐ x ∂μ, |u x| ≤ F := by
    filter_upwards [ae_le_eLpNormEssSup (f := u) (μ := μ)] with x hx
    rw [← eLpNorm_exponent_top hu.aestronglyMeasurable] at hx
    have h := ENNReal.toReal_mono hu.eLpNorm_ne_top hx
    rw [toReal_enorm, Real.norm_eq_abs] at h
    exact h.trans hbound
  refine (normalizedL2On_sub_average_le_sub_const hWpos hWtop hu₁ hsq 0).trans ?_
  simp only [sub_zero]
  apply normalizedL2On_le_of_sq_le hF
  unfold volumeAverage
  have hint : (∫ x in W, u x ^ 2) ≤ (volume W).toReal * F ^ 2 := by
    have hsq' : ∀ᵐ x ∂μ, u x ^ 2 ≤ F ^ 2 :=
      hbound'.mono fun _ hx => (sq_le_sq).2 (by simpa only [abs_of_nonneg hF] using hx)
    have h := integral_mono_ae hsq (integrable_const (F ^ 2)) hsq'
    rwa [setIntegral_const, smul_eq_mul, measureReal_def] at h
  exact (mul_le_mul_of_nonneg_left hint (inv_nonneg.mpr hW.le)).trans_eq (by field_simp)

/-- The clipped scalar datum and its divergence lift control the
oscillation-plus-forcing quantity. -/
theorem bilinear_restricted_holder_datum {d : ℕ} {Q : Set (Vec d)} {u : Vec d → ℝ}
    {g : Vec d → Vec d} (m : ℤ) (y : Vec d) {σ F G : ℝ} (hσ : 0 < σ)
    (hF : 0 ≤ F) (hu : MemLp u ∞ (volume.restrict Q))
    (huF : lpNorm u ∞ (volume.restrict Q) ≤ F)
    (hg : pairingHolderSeminormOn (closure Q) (1 / 2) (HilbertVec.ofVec ∘ g) < ∞)
    (hgG : (pairingHolderSeminormOn (closure Q) (1 / 2) (HilbertVec.ofVec ∘ g)).toReal ≤ G) :
    let W := openCube y ((3 : ℝ) ^ m)
    W ⊆ Q →
      holdercutDataSeminorm W g < ∞ ∧
      holdercutEstimateDatum m y σ u g ≤ F + σ⁻¹ * (3 : ℝ) ^ (3 * (m : ℝ) / 2) * G := by
  intro W hsub
  have hμ := Measure.restrict_mono hsub (le_refl volume)
  have hV : 0 < (volume W).toReal := by
    change 0 < (volume (openCube y ((3 : ℝ) ^ m))).toReal
    have hr : 0 < (3 : ℝ) ^ m := zpow_pos (by norm_num) _
    rw [Classical.volume_openCube_side _ hr, ENNReal.toReal_ofReal (pow_nonneg hr.le _)]
    exact pow_pos hr _
  have hL : lpNorm u ∞ (volume.restrict W) ≤ F := by
    rw [← toReal_eLpNorm] at huF ⊢
    exact (ENNReal.toReal_mono hu.eLpNorm_ne_top (eLpNorm_mono_measure u hμ)).trans huF
  have hosc := bounded_oscillation_le hV (hu.mono_measure hμ) hF hL
  have hsem : holdercutDataSeminorm W g ≤
      pairingHolderSeminormOn (closure Q) (1 / 2) (HilbertVec.ofVec ∘ g) := by
    rw [perturb_half_holder_data]
    exact perturb_holder_mono (hsub.trans subset_closure)
  exact ⟨hsem.trans_lt hg, add_le_add hosc
    (mul_le_mul_of_nonneg_left ((ENNReal.toReal_mono hg.ne hsem).trans hgG)
      (by positivity))⟩

end SpontaneousStochasticity.Bilinear
