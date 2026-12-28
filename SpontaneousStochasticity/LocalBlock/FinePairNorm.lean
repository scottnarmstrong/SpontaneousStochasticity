module

public import SpontaneousStochasticity.Interfaces.Blocksetup
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

import SpontaneousStochasticity.Interfaces.Blocksetup
import SpontaneousStochasticity.Classical.CubeGeometry
import SpontaneousStochasticity.Perturb.HolderCalculus
import Algsuperdiff.Section4.Provider.Homogenization.HomCGFinalGagliardo
import Algsuperdiff.Section5.Provider.DivergenceContraction
import Algsuperdiff.Section5.Support.BallAverageRepresentative

/-! # Restricting the top solution and load to a fine pairing window -/

public section

namespace SpontaneousStochasticity.LocalBlock

open Homogenization MeasureTheory Pairing
open Interfaces.Blocksetup
open scoped ENNReal Matrix.Norms.Elementwise

private theorem localBlock_holderSeminorm_restrict {d : ℕ} {E : Type*}
    [NormedAddCommGroup E] {U V : Set (Vec d)} (hUV : U ⊆ V) (α : ℝ)
    (f : Vec d → E) :
    pairingHolderSeminormOn U α f ≤ pairingHolderSeminormOn V α f := by
  unfold pairingHolderSeminormOn
  refine iSup_le fun x => iSup_le fun hx => iSup_le fun y => iSup_le fun hy => ?_
  exact le_iSup_of_le x (le_iSup_of_le (hUV hx)
    (le_iSup_of_le y (le_iSup_of_le (hUV hy) le_rfl)))

private theorem localBlock_holderSeminorm_add {d : ℕ} {E : Type*}
    [NormedAddCommGroup E] (U : Set (Vec d)) (α : ℝ) (f g : Vec d → E) :
    pairingHolderSeminormOn U α (f + g) ≤
      pairingHolderSeminormOn U α f + pairingHolderSeminormOn U α g := by
  unfold pairingHolderSeminormOn
  refine iSup_le fun x => iSup_le fun hx => iSup_le fun y => iSup_le fun hy =>
    iSup_le fun hxy => ?_
  let t := euclideanDist x y ^ α
  have ht : 0 ≤ t := Real.rpow_nonneg (euclideanDist_nonneg _ _) _
  have hs : (f + g) x - (f + g) y = (f x - f y) + (g x - g y) := by
    simp only [Pi.add_apply, add_sub_add_comm]
  rw [hs]
  calc
    _ ≤ ENNReal.ofReal ((‖f x - f y‖ + ‖g x - g y‖) / t) :=
      ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right (norm_add_le _ _) ht)
    _ = ENNReal.ofReal (‖f x - f y‖ / t) + ENNReal.ofReal (‖g x - g y‖ / t) := by
      rw [add_div, ENNReal.ofReal_add (div_nonneg (norm_nonneg _) ht) (div_nonneg (norm_nonneg _) ht)]
    _ ≤ _ := by
      have hterm (a : Vec d → E) : ENNReal.ofReal (‖a x - a y‖ / t) ≤
          ⨆ x ∈ U, ⨆ y ∈ U, ⨆ _ : x ≠ y, ENNReal.ofReal (‖a x - a y‖ / euclideanDist x y ^ α) :=
        le_iSup_of_le x (le_iSup_of_le hx (le_iSup_of_le y (le_iSup_of_le hy
          (le_iSup_of_le hxy le_rfl))))
      exact add_le_add (hterm f) (hterm g)

private theorem localBlock_normalizedLoadWeight_le {m h : ℤ} {β gamma σ sigmaTop : ℝ}
    (hh : 0 ≤ h) (hβγ : β + gamma ≤ 1) (hσ : 0 < σ) (hsigmaTop : 0 < sigmaTop)
    (hcomp : sigmaTop ≤ 5 / 3 * (3 : ℝ) ^ (gamma * (h : ℝ)) * σ) :
    σ⁻¹ * (3 : ℝ) ^ ((1 - β) * (m : ℝ)) ≤
      2 * (sigmaTop⁻¹ * (3 : ℝ) ^ ((1 - β) * ((m + h : ℤ) : ℝ))) := by
  let L := (3 : ℝ) ^ ((1 - β) * (m : ℝ))
  let T := (3 : ℝ) ^ ((1 - β) * ((m + h : ℤ) : ℝ))
  let B := (3 : ℝ) ^ (gamma * (h : ℝ))
  have hL : 0 < L := by dsimp [L]; positivity
  have hT : 0 < T := by dsimp [T]; positivity
  have hBL : B * L ≤ T := by
    dsimp [B, L, T]
    rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 3)]
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 3)
    push_cast
    have hc : gamma * (h : ℝ) ≤ (1 - β) * (h : ℝ) :=
      mul_le_mul_of_nonneg_right (by linarith only [hβγ]) (by exact_mod_cast hh)
    linarith only [hc]
  have h := mul_le_mul_of_nonneg_right hcomp hL.le
  calc
    _ = sigmaTop⁻¹ * ((sigmaTop * L) * σ⁻¹) := by field_simp; ring
    _ ≤ sigmaTop⁻¹ * (((5 / 3 * B * σ) * L) * σ⁻¹) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h (by positivity)) (by positivity)
    _ = sigmaTop⁻¹ * (5 / 3 * (B * L)) := by field_simp
    _ ≤ sigmaTop⁻¹ * (2 * T) := mul_le_mul_of_nonneg_left
      ((mul_le_mul_of_nonneg_left hBL (by norm_num)).trans
        (mul_le_mul_of_nonneg_right (by norm_num : (5 / 3 : ℝ) ≤ 2) hT.le))
      (inv_nonneg.mpr hsigmaTop.le)
    _ = _ := by dsimp [T]; ring

end SpontaneousStochasticity.LocalBlock
