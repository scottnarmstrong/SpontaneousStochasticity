module

public import SpontaneousStochasticity.Pairing.Basic
import SpontaneousStochasticity.Classical.CubeGeometry
public import SpontaneousStochasticity.Holdercut.Finite
import Homogenization.Sobolev.Fractional.ContinuousInterpolation.UnitCubeGeometry

/-! # Euclidean Hölder seminorms and local centering -/

public section

namespace SpontaneousStochasticity.Perturb

open Homogenization MeasureTheory Set Pairing
open scoped ENNReal

variable {d : ℕ} {E : Type*} [NormedAddCommGroup E] {U V : Set (Vec d)}

theorem perturb_holder_mono {α : ℝ} {f : Vec d → E} (h : U ⊆ V) :
    pairingHolderSeminormOn U α f ≤ pairingHolderSeminormOn V α f := by
  refine iSup_le fun x => iSup_le fun hx => iSup_le fun y => iSup_le fun hy => iSup_le fun hxy => ?_
  exact le_iSup_of_le x (le_iSup_of_le (h hx) (le_iSup_of_le y (le_iSup_of_le (h hy)
    (le_iSup_of_le hxy le_rfl))))

private theorem perturb_dist_pos {x y : Vec d} (hxy : x ≠ y) : 0 < euclideanDist x y :=
  lt_of_le_of_ne (euclideanDist_nonneg _ _) (Ne.symm (euclideanDist_eq_zero_iff.not.mpr hxy))

theorem perturb_pair_norm_le {α : ℝ} {f : Vec d → E}
    (hf : pairingHolderSeminormOn U α f < ∞) {x y : Vec d} (hx : x ∈ U) (hy : y ∈ U) :
    ‖f x - f y‖ ≤ (pairingHolderSeminormOn U α f).toReal * euclideanDist x y ^ α := by
  rcases eq_or_ne x y with rfl | hxy
  · rw [sub_self, norm_zero]
    exact mul_nonneg ENNReal.toReal_nonneg (Real.rpow_nonneg (euclideanDist_nonneg _ _) _)
  have he : ENNReal.ofReal (‖f x - f y‖ / euclideanDist x y ^ α) ≤
      pairingHolderSeminormOn U α f :=
    le_iSup_of_le x (le_iSup_of_le hx (le_iSup_of_le y (le_iSup_of_le hy (le_iSup_of_le hxy le_rfl))))
  have hpos := Real.rpow_pos_of_pos (perturb_dist_pos hxy) α
  apply (div_le_iff₀ hpos).mp
  simpa only [ENNReal.toReal_ofReal (div_nonneg (norm_nonneg _) hpos.le)] using
    ENNReal.toReal_mono hf.ne he

theorem perturb_holder_le_of_pairs {α C : ℝ} {f : Vec d → E}
    (h : ∀ x ∈ U, ∀ y ∈ U, ‖f x - f y‖ ≤ C * euclideanDist x y ^ α) :
    pairingHolderSeminormOn U α f ≤ ENNReal.ofReal C := by
  refine iSup_le fun x => iSup_le fun hx => iSup_le fun y => iSup_le fun hy => iSup_le fun hxy => ?_
  exact ENNReal.ofReal_le_ofReal ((div_le_iff₀
    (Real.rpow_pos_of_pos (perturb_dist_pos hxy) _)).mpr (h x hx y hy))

/-- The half-Hölder load seminorm used by the local depth is the same
Euclidean seminorm as in the main estimate. -/
theorem perturb_half_holder_data (U : Set (Vec d)) (f : Vec d → Vec d) :
    Holdercut.holdercutDataSeminorm U f =
      pairingHolderSeminormOn U (1 / 2) (HilbertVec.ofVec ∘ f) := by
  simp only [Holdercut.holdercutDataSeminorm, pairingHolderSeminormOn, Function.comp_apply,
    euclideanDist, euclideanNorm_eq_norm_ofVec]
  have he (x y : Vec d) : HilbertVec.ofVec (f x - f y) =
      HilbertVec.ofVec (f x) - HilbertVec.ofVec (f y) := (HilbertVec.ofVecL d).map_sub _ _
  simp only [he]

/-- Difference from the mean is bounded by the largest difference from
the evaluation point. -/
theorem perturb_sub_average_le (hU : MeasurableSet U) (hvol : volume U ≠ ∞)
    (hpos : 0 < (volume U).toReal) {v : Vec d → ℝ} (hv : IntegrableOn v U)
    {x : Vec d} {C : ℝ} (h : ∀ y ∈ U, |v x - v y| ≤ C) :
    |v x - volumeAverage U v| ≤ C := by
  let : IsFiniteMeasure (volume.restrict U) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hvol.lt_top⟩
  have he : v x - volumeAverage U v =
      (volume U).toReal⁻¹ * ∫ y in U, v x - v y := by
    rw [integral_sub (integrable_const _) hv, volumeAverage, setIntegral_const,
      smul_eq_mul, measureReal_def]
    field_simp
  have hi : ‖∫ y in U, v x - v y‖ ≤ C * (volume U).toReal := by
    have hh : ∀ᵐ y ∂volume.restrict U, ‖v x - v y‖ ≤ C := by
      filter_upwards [ae_restrict_mem hU] with y hy
      simpa only [Real.norm_eq_abs] using h y hy
    simpa only [Measure.real, Measure.restrict_apply_univ] using norm_integral_le_of_norm_le_const hh
  rw [he, abs_mul, abs_of_nonneg (inv_nonneg.mpr hpos.le), ← Real.norm_eq_abs]
  exact (mul_le_mul_of_nonneg_left hi (inv_nonneg.mpr hpos.le)).trans_eq (by field_simp)

/-- Any two points in a cube of side length (r) have Euclidean separation
bounded by (d r). -/
theorem perturb_cube_diameter {z x y : Vec d} {r : ℝ} (hr : 0 < r)
    (hx : x ∈ openCube z r) (hy : y ∈ openCube z r) :
    euclideanDist x y ≤ (d : ℝ) * r := by
  rw [Classical.openCube_eq_supBall z hr, Metric.mem_ball] at hx hy
  rw [euclideanDist, euclideanNorm_eq_norm_ofVec]
  refine (HilbertVec.norm_ofVec_le_mul_norm _).trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
  rw [← dist_eq_norm]
  linarith only [hx, hy, dist_triangle x z y, dist_comm z y]

/-- Downgrade the exponent of an increment using the cube diameter. -/
theorem perturb_holder_power_le {z x y : Vec d} {r α θ : ℝ} (hr : 0 < r)
    (hθ : 0 < θ) (hα : θ ≤ α)
    (hx : x ∈ openCube z r) (hy : y ∈ openCube z r) :
    euclideanDist x y ^ α ≤ ((d : ℝ) * r) ^ (α - θ) * euclideanDist x y ^ θ := by
  by_cases hxy : x = y
  · subst y
    simp [Real.zero_rpow hθ.ne', Real.zero_rpow (hθ.trans_le hα).ne']
  have hp := perturb_dist_pos hxy
  nth_rw 1 [show α = α - θ + θ by ring]
  rw [Real.rpow_add hp]
  exact mul_le_mul_of_nonneg_right
    (Real.rpow_le_rpow hp.le (perturb_cube_diameter hr hx hy) (sub_nonneg.mpr hα))
    (Real.rpow_nonneg hp.le _)

end SpontaneousStochasticity.Perturb
