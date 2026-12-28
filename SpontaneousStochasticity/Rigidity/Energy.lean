module

public import SpontaneousStochasticity.Statements.Defs.CurrentEnergy
import Mathlib.MeasureTheory.Function.LpSeminorm.SMul
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # Product lower bound and physical current energy -/

public section

namespace SpontaneousStochasticity.Rigidity

open Homogenization MeasureTheory TopologicalSpace
open scoped ENNReal

private theorem weighted_product_le (nu : ℝ) (hnu : 0 < nu) (a b : ℝ≥0∞) :
    2 * a * b ≤ ENNReal.ofReal nu * a ^ 2 + (ENNReal.ofReal nu)⁻¹ * b ^ 2 := by
  by_cases ha : a = ⊤
  · subst a
    simp [hnu]
  by_cases hb : b = ⊤
  · subst b
    simp [ENNReal.ofReal_ne_top]
  rw [← ENNReal.ofReal_toReal ha, ← ENNReal.ofReal_toReal hb]
  rw [← ENNReal.ofReal_inv_of_pos hnu]
  simp only [← ENNReal.ofReal_pow ENNReal.toReal_nonneg,
    ← ENNReal.ofReal_mul hnu.le, ← ENNReal.ofReal_mul (inv_nonneg.mpr hnu.le)]
  rw [← ENNReal.ofReal_add (mul_nonneg hnu.le (sq_nonneg _))
    (mul_nonneg (inv_nonneg.mpr hnu.le) (sq_nonneg _))]
  have htwo : (2 : ℝ≥0∞) = ENNReal.ofReal 2 := by norm_num
  rw [htwo, ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2),
    ← ENNReal.ofReal_mul (mul_nonneg (by norm_num) ENNReal.toReal_nonneg)]
  apply ENNReal.ofReal_le_ofReal
  apply (le_of_mul_le_mul_left · hnu)
  have he : nu * (nu * a.toReal ^ 2 + nu⁻¹ * b.toReal ^ 2) =
      (nu * a.toReal) ^ 2 + b.toReal ^ 2 := by
    field_simp
  rw [he]
  convert two_mul_le_add_sq (nu * a.toReal) b.toReal using 1; ring

/-- The trial energy bounds twice the product of the two residual norms. -/
theorem rigidity_product_le_currentEnergy {d : ℕ} {gamma : ℝ}
    (hg : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32) (k : OmegaReg d gamma)
    {Q : Opens (Vec d)} (nu : {v : ℝ // 0 < v})
    (v : H1Function (Q : Set (Vec d))) (j : CurrentWithDivergence Q) :
    let mu := volume.restrict (Q : Set (Vec d))
    2 * eLpNorm (fun x => WithLp.toLp 2 (v.grad x)) 2 mu *
      eLpNorm (currentResidual hg k v j) 2 mu ≤ currentEnergy hg k nu v j :=
  weighted_product_le nu.1 nu.2 _ _

/-- For the physical current, both energy terms equal the viscous dissipation. -/
theorem rigidity_currentEnergy_of_physical {d : ℕ} {gamma : ℝ}
    (hg : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32) (k : OmegaReg d gamma)
    {Q : Opens (Vec d)} (nu : {v : ℝ // 0 < v})
    (v : H1Function (Q : Set (Vec d))) (j : CurrentWithDivergence Q)
    (hj : ∀ᵐ x ∂volume.restrict (Q : Set (Vec d)),
      j.1.1 x = nu.1 • WithLp.toLp 2 (v.grad x) +
        WithLp.toLp 2 (matVecMul (anchoredStream hg k x) (v.grad x))) :
    let mu := volume.restrict (Q : Set (Vec d))
    let a := eLpNorm (fun x => WithLp.toLp 2 (v.grad x)) 2 mu
    let b := eLpNorm (currentResidual hg k v j) 2 mu
    currentEnergy hg k nu v j = 2 * ENNReal.ofReal nu.1 * a ^ 2 ∧
      currentEnergy hg k nu v j = 2 * a * b := by
  intro mu a b
  let t := ENNReal.ofReal nu.1
  have ht0 : t ≠ 0 := (ENNReal.ofReal_pos.mpr nu.2).ne'
  have ht : t ≠ ⊤ := ENNReal.ofReal_ne_top
  have hres : currentResidual hg k v j =ᵐ[mu]
      nu.1 • (fun x => WithLp.toLp 2 (v.grad x)) := by
    filter_upwards [hj] with x hx
    change j.1.1 x - _ = _
    rw [hx, add_sub_cancel_right]
    rfl
  have hb : b = t * a := by
    change eLpNorm (currentResidual hg k v j) 2 mu = _
    rw [eLpNorm_congr_ae hres, eLpNorm_const_smul, ← ofReal_norm, Real.norm_of_nonneg nu.2.le]
  have he : currentEnergy hg k nu v j = t * a ^ 2 + t⁻¹ * b ^ 2 := rfl
  rw [he, hb, mul_pow]
  have hcancel : t⁻¹ * t ^ 2 = t := by
    rw [pow_two, ← mul_assoc, ENNReal.inv_mul_cancel ht0 ht, one_mul]
  rw [← mul_assoc, hcancel, ← two_mul]
  constructor
  · ac_rfl
  · rw [pow_two]
    ac_rfl

end SpontaneousStochasticity.Rigidity
