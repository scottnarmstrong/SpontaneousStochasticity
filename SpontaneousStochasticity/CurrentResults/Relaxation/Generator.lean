module

public import SpontaneousStochasticity.CurrentResults.Interfaces.Variational
import Mathlib.Data.EReal.Inv

/-! # The adjoint graph formula and the quantitative gap in Proposition 10.5 -/

public section

namespace SpontaneousStochasticity.CurrentResults.Relaxation

open Homogenization TopologicalSpace Yaglom
open scoped ENNReal

section Hilbert

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  (lam : PosReal) (R : H →L[ℝ] H) (u w : H)

private theorem test_identity (h : H) :
    let z := R.adjoint h
    let y := lam.1 • z - h
    2 * inner ℝ (u - R (lam.1 • u + w)) h - inner ℝ h (dissipationOperator lam R h) =
      inner ℝ z y - 2 * inner ℝ u y - 2 * inner ℝ w z := by
  intro z y
  have hlin : inner ℝ (u - R (lam.1 • u + w)) h = -inner ℝ u y - inner ℝ w z := by
    rw [inner_sub_left, ← R.adjoint_inner_right, inner_add_left, real_inner_smul_left]
    unfold y z
    rw [inner_sub_right, real_inner_smul_right]
    ring
  have hquad : inner ℝ h (dissipationOperator lam R h) = -inner ℝ z y := by
    unfold y z
    rw [dissipationOperator, sub_apply, smul_apply, smul_apply, add_apply,
      ContinuousLinearMap.comp_apply,
      inner_sub_right, real_inner_smul_right, real_inner_smul_right, inner_add_right,
      ← R.adjoint_inner_left h h, ← R.adjoint_inner_left (R.adjoint h) h,
      inner_sub_right, real_inner_smul_right, real_inner_comm h (R.adjoint h)]
    ring
  rw [hlin, hquad]
  ring

private theorem residual_bound
    (hD : ∀ h, inner ℝ h (dissipationOperator lam R h) ≤ (4 * lam.1)⁻¹ * ‖h‖ ^ 2) :
    ENNReal.ofReal (4 * lam.1 * ‖u - R (lam.1 • u + w)‖ ^ 2) ≤ residualSup lam R u w := by
  let q := u - R (lam.1 • u + w)
  let c := 4 * lam.1
  have hc : 0 < c := mul_pos (by norm_num) lam.2
  refine le_iSup_of_le (c • q) (ENNReal.ofReal_le_ofReal ?_)
  have h := hD (c • q)
  change _ ≤ c⁻¹ * ‖c • q‖ ^ 2 at h
  rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, ← mul_assoc, sq c,
    inv_mul_cancel_left₀ hc.ne'] at h
  change c * ‖q‖ ^ 2 ≤ 2 * inner ℝ q (c • q) - _
  rw [real_inner_smul_right, real_inner_self_eq_norm_sq]
  linarith only [h]

/-- Testing the residual functional at four times the discount times the
resolvent error gives the gap, including an infinite relaxed energy. -/
theorem quantitative_gap
    (hD : ∀ h, inner ℝ h (dissipationOperator lam R h) ≤ (4 * lam.1)⁻¹ * ‖h‖ ^ 2)
    {Φ : ℝ≥0∞}
    (he : (Φ : EReal) = (inner ℝ u w : EReal) +
      ((1 / 2 : ℝ) : EReal) * residualSup lam R u w) :
    ((2 * lam.1 * ‖u - R (lam.1 • u + w)‖ ^ 2 : ℝ) : EReal) ≤
      (Φ : EReal) - (inner ℝ u w : EReal) := by
  rw [he, EReal.add_sub_cancel_left]
  have hl := lam.2
  have h := EReal.coe_ennreal_le_coe_ennreal_iff.mpr (residual_bound lam R u w hD)
  rw [EReal.coe_ennreal_ofReal, max_eq_left (by positivity)] at h
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h
    (EReal.coe_nonneg.mpr (by norm_num : (0 : ℝ) ≤ 1 / 2)))
  rw [← EReal.coe_mul, EReal.coe_le_coe_iff]
  exact le_of_eq (by ring)

end Hilbert

variable {d : ℕ} {Q : Opens (Vec d)} {L : Vec d → PathLaw d}
local notation "H" => ScalarL2 (Q : Set (Vec d))

/-- The full adjoint graph is parametrized by the right hand side of
the reversed resolvent. Zero in the graph permits taking positive parts. -/
theorem generator_eq {lam : PosReal} {R : H →L[ℝ] H}
    (graph : ∀ z y, AdjointValue L Q z y ↔ z = R.adjoint (lam.1 • z - y)) (u w : H) :
    generatorSup L Q u w = (residualSup lam R u w : EReal) := by
  have test (h : H) : AdjointValue L Q (R.adjoint h) (lam.1 • R.adjoint h - h) := by
    rw [graph, sub_sub_cancel]
  have bound (z y : H) (hy : AdjointValue L Q z y) :
      ((inner ℝ z y - 2 * inner ℝ u y - 2 * inner ℝ w z : ℝ) : EReal) ≤
        generatorSup L Q u w :=
    le_iSup_of_le z (le_iSup_of_le y (le_iSup_of_le hy le_rfl))
  have hzero : 0 ≤ generatorSup L Q u w := by
    simpa using bound _ _ (test 0)
  apply le_antisymm
  · unfold generatorSup
    refine iSup_le fun z => iSup_le fun y => iSup_le fun hy => ?_
    have hz := (graph z y).mp hy
    let h := lam.1 • z - y
    have hf := test_identity lam R u w h
    dsimp only at hf
    rw [show R.adjoint h = z from hz.symm, show lam.1 • z - h = y from sub_sub_cancel ..] at hf
    rw [← hf]
    refine le_trans ?_ (EReal.coe_ennreal_le_coe_ennreal_iff.mpr
      (le_iSup (fun g => ENNReal.ofReal (2 * inner ℝ (u - R (lam.1 • u + w)) g -
        inner ℝ g (dissipationOperator lam R g))) h))
    rw [EReal.coe_ennreal_ofReal]
    exact EReal.coe_le_coe (le_max_left _ _)
  · rw [← EReal.coe_toENNReal hzero, EReal.coe_ennreal_le_coe_ennreal_iff]
    refine iSup_le fun h => ?_
    rw [test_identity]
    exact EReal.toENNReal_le_toENNReal (bound _ _ (test h))

end SpontaneousStochasticity.CurrentResults.Relaxation
