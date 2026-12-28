module

public import SpontaneousStochasticity.Radial.Mollifier
public import SpontaneousStochasticity.BlockDuality.OpenCube
public import Homogenization.Book.Ch03.ABK26.NegativeBesov
public import Homogenization.Besov.Negative
public import Homogenization.Multiscale.Projection
public import Homogenization.Multiscale.NormalizedNorms
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Normed.MulAction
import SpontaneousStochasticity.Classical.CubeGeometry

/-! # The rescaled radial mollifier as a normalized small-cube test -/

public section

namespace SpontaneousStochasticity.Energy

open Homogenization MeasureTheory Radial
open scoped ENNReal NNReal

/-- After division by one constant fixed by the unit kernel, its rescalings
are admissible in the block duality lemma. The small-cube average recovers
the convolution at the origin with precisely the same constant. -/
theorem block_mollifier_test {d : ℕ} (ζ : Vec d → ℝ)
    (hζ : ContDiff ℝ (⊤ : ℕ∞) ζ) (hcs : HasCompactSupport ζ)
    (hs : tsupport ζ ⊆ {x | euclideanNorm x < (1 / 2 : ℝ)}) :
    ∃ C : ℝ, 0 < C ∧ ∀ m : ℤ,
      let r := (3 : ℝ) ^ m
      let Q := openCube (0 : Vec d) r
      let φ (x : Vec d) := C⁻¹ * ζ (r⁻¹ • (-x))
      ∃ K : ℝ≥0,
        tsupport φ ⊆ closure Q ∧ LipschitzWith K φ ∧ (∀ x, |φ x| + r * (K : ℝ) ≤ 1) ∧
        ∀ w : Vec d → HilbertVec d,
          (∫ x, radialMollifier ζ m (-x) • w x) = C • (⨍ x in Q, φ x • w x ∂volume) := by
  obtain ⟨B, hB⟩ := hcs.exists_bound_of_continuous hζ.continuous
  obtain ⟨K₀, hK₀⟩ := hζ.lipschitzWith_of_hasCompactSupport hcs (by simp)
  let C := (max B 0) + (K₀ : ℝ) + 1
  have hC : 0 < C := add_pos_of_nonneg_of_pos
    (add_nonneg (le_max_right _ _) K₀.2) zero_lt_one
  refine ⟨C, hC, ?_⟩
  intro m r Q φ
  have hr : 0 < r := by dsimp only [r]; positivity
  let K := ‖C⁻¹‖₊ * (K₀ * ‖r⁻¹‖₊)
  have he (x : Vec d) : x ∉ Q → ζ (r⁻¹ • (-x)) = 0 := by
    intro hx
    by_contra hζx
    have hmem := hs (subset_tsupport ζ hζx)
    have hnorm : ‖r⁻¹ • (-x)‖ ≤ euclideanNorm (r⁻¹ • (-x)) := by
      rw [euclideanNorm_eq_norm_ofVec]
      exact HilbertVec.norm_le_norm_ofVec _
    have hx' : ‖x‖ < r / 2 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr.le), norm_neg] at hnorm
      have h := (hnorm.trans_lt hmem)
      rw [← div_eq_inv_mul] at h
      simpa only [div_eq_mul_inv, one_mul, mul_comm] using (div_lt_iff₀ hr).mp h
    apply hx
    change x ∈ openCube (0 : Vec d) r
    rw [Classical.openCube_eq_supBall 0 hr, Metric.mem_ball, dist_zero_right]
    exact hx'
  refine ⟨K, ?_, ?_, ?_, ?_⟩
  · apply closure_mono
    intro x hx
    by_contra h
    exact hx (show φ x = 0 by dsimp only [φ]; rw [he x h, mul_zero])
  · have hl : LipschitzWith ‖r⁻¹‖₊ (fun x : Vec d => r⁻¹ • (-x)) := by
      apply LipschitzWith.of_dist_le_mul
      intro x y
      simp only [dist_eq_norm, ← smul_sub, norm_smul, neg_sub_neg, norm_sub_rev, coe_nnnorm, le_refl]
    exact (lipschitzWith_smul C⁻¹).comp (hK₀.comp hl)
  · intro x
    have hk : r * (K : ℝ) = C⁻¹ * (K₀ : ℝ) := by
      dsimp only [K, NNReal.coe_mul, coe_nnnorm]
      rw [Real.norm_of_nonneg (inv_nonneg.mpr hC.le), Real.norm_of_nonneg (inv_nonneg.mpr hr.le)]
      calc
        _ = (r * r⁻¹) * (C⁻¹ * (K₀ : ℝ)) := by ring
        _ = _ := by rw [mul_inv_cancel₀ hr.ne', one_mul]
    rw [hk]
    change |C⁻¹ * ζ (r⁻¹ • (-x))| + _ ≤ 1
    rw [abs_mul, abs_of_nonneg (inv_nonneg.mpr hC.le), ← mul_add, ← div_eq_inv_mul]
    exact (div_le_one hC).mpr (by
      have h := (hB (r⁻¹ • (-x))).trans (le_max_left B 0)
      rw [Real.norm_eq_abs] at h
      dsimp only [C]
      linarith only [h])
  · intro w
    have hV : volume Q = ENNReal.ofReal (r ^ d) := Classical.volume_openCube_side 0 hr
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Q) (f := fun x => radialMollifier ζ m (-x) • w x)
      (fun x hx => by dsimp only [radialMollifier]; rw [show (3 : ℝ) ^ m = r from rfl, he x hx, mul_zero, zero_smul]),
      setAverage_eq', integral_smul_measure, hV, ENNReal.toReal_inv,
      ENNReal.toReal_ofReal (pow_nonneg hr.le _), ← integral_smul, ← integral_smul]
    apply integral_congr_ae
    refine ae_of_all _ fun x => ?_
    change ((r ^ d)⁻¹ * ζ (r⁻¹ • (-x))) • w x =
      C • ((r ^ d)⁻¹ • ((C⁻¹ * ζ (r⁻¹ • (-x))) • w x))
    rw [smul_smul, smul_smul]
    congr 1
    calc
      _ = (C * C⁻¹) * ((r ^ d)⁻¹ * ζ (r⁻¹ • (-x))) := by rw [mul_inv_cancel₀ hC.ne', one_mul]
      _ = _ := by ring

end SpontaneousStochasticity.Energy
