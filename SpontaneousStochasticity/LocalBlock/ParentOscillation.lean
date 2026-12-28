module

public import SpontaneousStochasticity.Pairing.Basic
import all SpontaneousStochasticity.LocalBlock.FractionalLoad
import Homogenization.Sobolev.Foundations.PoincareLpIntegral

/-! # Oscillation of a top-scale admissible function on a parent window -/

public section

namespace SpontaneousStochasticity.LocalBlock

open MeasureTheory Homogenization Pairing
open scoped ENNReal

private theorem localBlock_pairOscillation_point {d : ℕ} (a : ℤ)
    (β σ : ℝ) (V : Set (Vec d)) (u : Vec d → ℝ) (F : Vec d → Vec d)
    (hpair : holderPairNorm a β σ V u F ≤ 1)
    {x y : Vec d} (hx : x ∈ V) (hy : y ∈ V) :
    |u x - u y| ≤ (3 : ℝ) ^ (β * (a : ℝ)) * euclideanDist x y ^ (1 - β) := by
  by_cases hxy : x = y
  · subst y
    rw [sub_self, abs_zero]
    exact mul_nonneg (Real.rpow_nonneg (by norm_num) _)
      (Real.rpow_nonneg (euclideanDist_nonneg _ _) _)
  let t := euclideanDist x y ^ (1 - β)
  have ht : 0 < t := by
    apply Real.rpow_pos_of_pos
    rw [euclideanDist_eq_norm_sub_ofVec]
    apply norm_pos_iff.mpr
    intro he
    exact hxy ((HilbertVec.continuousLinearEquivVec d).symm.injective (sub_eq_zero.mp he))
  have hk : ENNReal.ofReal (|u x - u y| / t) ≤ pairingHolderSeminormOn V (1 - β) u := by
    unfold pairingHolderSeminormOn
    rw [← Real.norm_eq_abs]
    exact le_iSup_of_le x (le_iSup_of_le hx (le_iSup_of_le y (le_iSup_of_le hy
      (le_iSup_of_le hxy le_rfl))))
  let A := (3 : ℝ) ^ (-β * (a : ℝ))
  have hA : 0 < A := by dsimp [A]; positivity
  have hb : ENNReal.ofReal (A * (|u x - u y| / t)) ≤ ENNReal.ofReal 1 := by
    rw [ENNReal.ofReal_mul hA.le, ENNReal.ofReal_one]
    exact (mul_le_mul_right hk _).trans ((le_add_right le_rfl).trans hpair)
  have hreal := (ENNReal.ofReal_le_ofReal_iff one_pos.le).mp hb
  have hAinv : A⁻¹ = (3 : ℝ) ^ (β * (a : ℝ)) := by
    dsimp [A]
    rw [show -β * (a : ℝ) = -(β * (a : ℝ)) by ring, Real.rpow_neg (by norm_num), inv_inv]
  rw [← mul_div_assoc] at hreal
  have hp := (div_le_iff₀ ht).mp hreal
  rw [one_mul, mul_comm] at hp
  exact ((le_div_iff₀ hA).mpr hp).trans_eq (by rw [div_eq_mul_inv, hAinv, mul_comm])

/-- The Hölder normalization bounds the pointwise centered oscillation
on the `n₂ + 3` parent window by a dimensional constant times `3^n₂`. -/
theorem localBlock_parentOscillation {d : ℕ} [NeZero d] {m h n : ℤ}
    (hmn : m ≤ n) {β σ : ℝ} (hβ : 0 ≤ β) (hβ₁ : β ≤ 1 / 4)
    (hscale : (3 : ℝ) ^ (β * (h : ℝ)) ≤ 2)
    (z : Vec d) (V : Set (Vec d)) (u : Vec d → ℝ) (F : Vec d → Vec d)
    (hpair : holderPairNorm (m + h) β σ V u F ≤ 1) :
    let U := openCube z ((3 : ℝ) ^ (n + 3))
    U ⊆ V → IntegrableOn u U →
      ∀ x ∈ U, |u x - volumeAverage U u| ≤ 54 * (d : ℝ) * (3 : ℝ) ^ n := by
  intro U hUV hu x hx
  let R := (3 : ℝ) ^ (n + 3)
  have hR : 0 < R := by dsimp [R]; positivity
  have hU : MeasurableSet U := by
    rw [show U = Metric.ball z (R / 2) from Classical.openCube_eq_supBall z hR]
    exact measurableSet_ball
  have hvol : volume U = ENNReal.ofReal (R ^ d) := Classical.volume_openCube_side z hR
  have hvolR : 0 < (volume U).toReal := by
    rw [hvol, ENNReal.toReal_ofReal (by positivity)]
    positivity
  let : IsFiniteMeasure (volume.restrict U) := ⟨by
    rw [Measure.restrict_apply_univ, hvol]; exact ENNReal.ofReal_lt_top⟩
  let B := 54 * (d : ℝ) * (3 : ℝ) ^ n
  have hpoint (y : Vec d) (hy : y ∈ U) : ‖u x - u y‖ ≤ B := by
    rw [Real.norm_eq_abs]
    refine (localBlock_pairOscillation_point (m + h) β σ V u F hpair (hUV hx) (hUV hy)).trans ?_
    have ht := localBlock_euclideanDist_le_cube_side hR hx hy
    have hα : 0 ≤ 1 - β := by linarith only [hβ₁]
    have hd : (1 : ℝ) ≤ d := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne d)
    have hd' : (d : ℝ) ^ (1 - β) ≤ d := by
      exact (Real.rpow_le_rpow_of_exponent_le hd (sub_le_self 1 hβ)).trans_eq (Real.rpow_one _)
    have hR' : R ^ (1 - β) = R * (3 : ℝ) ^ (-β * ((n + 3 : ℤ) : ℝ)) := by
      rw [show R = (3 : ℝ) ^ (n + 3) from rfl, ← Real.rpow_intCast_mul (by norm_num : (0 : ℝ) ≤ 3),
        ← Real.rpow_intCast 3 (n + 3), ← Real.rpow_add (by norm_num : (0 : ℝ) < 3)]
      congr 1
      ring
    calc
      _ ≤ (3 : ℝ) ^ (β * ((m + h : ℤ) : ℝ)) * (((d : ℝ) * R) ^ (1 - β)) :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (euclideanDist_nonneg _ _) ht hα) (by positivity)
      _ = (3 : ℝ) ^ (β * ((m + h - (n + 3) : ℤ) : ℝ)) * ((d : ℝ) ^ (1 - β) * R) := by
        rw [Real.mul_rpow (by positivity : 0 ≤ (d : ℝ)) hR.le, hR']
        have he : (3 : ℝ) ^ (β * ((m + h : ℤ) : ℝ)) *
            (3 : ℝ) ^ (-β * ((n + 3 : ℤ) : ℝ)) =
            (3 : ℝ) ^ (β * ((m + h - (n + 3) : ℤ) : ℝ)) := by
          rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 3)]
          congr 1
          push_cast
          ring
        rw [← he]
        ac_rfl
      _ ≤ 2 * ((d : ℝ) * R) := by
        have hle : (3 : ℝ) ^ (β * ((m + h - (n + 3) : ℤ) : ℝ)) ≤ 2 := by
          refine (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 3) ?_).trans hscale
          exact mul_le_mul_of_nonneg_left (Int.cast_le.mpr (by omega)) hβ
        exact mul_le_mul hle (mul_le_mul_of_nonneg_right hd' hR.le) (by positivity) (by norm_num)
      _ = _ := by
        dsimp [B, R]
        rw [zpow_add₀ (by norm_num : (3 : ℝ) ≠ 0)]
        norm_num
        ring
  have hInt : IntegrableOn (fun y => ‖u x - u y‖) U :=
    ((integrable_const (u x)).sub hu).norm
  have hv : volume U ≠ ⊤ := by rw [hvol]; exact ENNReal.ofReal_ne_top
  have hcmp := setIntegral_mono_on hInt (integrableOn_const hv) hU hpoint
  rw [setIntegral_const, smul_eq_mul, measureReal_def] at hcmp
  rw [← Real.norm_eq_abs]
  exact (norm_sub_integralAverage_le_volumeAverage_integral_norm_sub hu x hvolR).trans
    ((mul_le_mul_of_nonneg_left hcmp (inv_nonneg.mpr hvolR.le)).trans_eq (by
      rw [← mul_assoc, inv_mul_cancel₀ hvolR.ne', one_mul]))

end SpontaneousStochasticity.LocalBlock
