module

public import SpontaneousStochasticity.Statements.Defs.OmegaReg
public import Mathlib.Analysis.SpecialFunctions.Log.Base
import SpontaneousStochasticity.Model.OmegaReg.BallBounds

/-! # The three shell bounds on balls of arbitrary radius -/

public section

namespace SpontaneousStochasticity.Modulus

open Algsuperdiff.Frozen.Assumptions Homogenization Homogenization.Book.Ch02
open scoped Matrix.Norms.Elementwise

variable {d : ℕ} {gamma : ℝ}

/-- The normalized dyadic shell bounds with the amplitude in the definition
of `OmegaReg` supplied explicitly. -/
@[expose] def omegaRegWitness (j : ShellSequence d) (gamma A : ℝ) : Prop :=
  0 ≤ A ∧ ∀ (k : ℕ) (n : ℤ),
    let B : Set (Vec d) := {x | vecNorm x < (2 : ℝ) ^ k}
    let V := ⨆ x : B, matrixOperatorNorm (j n x.1)
    let D := ⨆ x : B, ShellField.matrixDerivativeNorm ((j n).deriv x.1)
    let L := sSup (insert 0 {r : ℝ | ∃ x y : B, x ≠ y ∧
      r = ShellField.matrixDerivativeNorm ((j n).deriv x.1 - (j n).deriv y.1) /
        vecNorm (x.1 - y.1)})
    Real.rpow 3 (-gamma * (n : ℝ)) * (V + (3 : ℝ) ^ n * D + (3 : ℝ) ^ (2 * n) * L) ≤
      A * Real.sqrt (1 + (k : ℝ) + n.natAbs)

/-- Existence of an amplitude witness is exactly membership in the event. -/
theorem mem_omegaReg_iff_exists_witness {j : ShellSequence d} :
    j ∈ OmegaReg d gamma ↔ ∃ A, omegaRegWitness j gamma A := Iff.rfl

private theorem vecNorm_zero : vecNorm (0 : Vec d) = 0 := by
  simp only [vecNorm, WithLp.toLp_zero, norm_zero]

private theorem ball_bddAbove {R : ℝ} (f : Vec d → ℝ) (hf : Continuous f) :
    BddAbove (Set.range fun x : {x : Vec d | vecNorm x < R} => f x) := by
  obtain ⟨C, hC⟩ :=
    (isCompact_closedBall (0 : Vec d) R).exists_bound_of_continuousOn hf.continuousOn
  refine ⟨C, ?_⟩
  rintro _ ⟨x, rfl⟩
  have hx : x.1 ∈ Metric.closedBall (0 : Vec d) R := by
    rw [Metric.mem_closedBall, dist_zero_right]
    exact (ShellField.norm_vec_le_vecNorm x.1).trans x.2.le
  exact (le_abs_self _).trans (hC x.1 hx)

private theorem derivLip_bddAbove (q : ShellField d) (R : ℝ) :
    BddAbove (insert 0 {r : ℝ | ∃ x y : {x : Vec d | vecNorm x < R}, x ≠ y ∧
      r = ShellField.matrixDerivativeNorm (q.deriv x.1 - q.deriv y.1) /
        vecNorm (x.1 - y.1)}) := by
  obtain ⟨C, hC⟩ :=
    (isCompact_closedBall (0 : Vec d) R).exists_bound_of_continuousOn
      q.secondDeriv.continuous.continuousOn
  let K := max C 0
  have hK : 0 ≤ K := le_max_right _ _
  refine ⟨(d : ℝ) ^ 2 * K, ?_⟩
  rintro r (rfl | ⟨x, y, _, rfl⟩)
  · positivity
  have h := (Model.omegaBall_convex R).norm_image_sub_le_of_norm_hasFDerivWithin_le (C := K)
    (fun z _ => (q.deriv_hasFDerivAt z).hasFDerivWithinAt)
    (fun z hz => (hC z (by
      rw [Metric.mem_closedBall, dist_zero_right]
      exact (ShellField.norm_vec_le_vecNorm z).trans (le_of_lt hz))).trans (le_max_left _ _))
    y.2 x.2
  have hn := (ShellField.matrixDerivativeNorm_le_sq_mul_norm _).trans
    (mul_le_mul_of_nonneg_left
      (h.trans (mul_le_mul_of_nonneg_left (ShellField.norm_vec_le_vecNorm _) hK))
      (sq_nonneg (d : ℝ)))
  exact div_le_of_le_mul₀ (vecNorm_nonneg _) (by positivity) (by rwa [← mul_assoc] at hn)

private theorem dyadic_radius {R : ℝ} (hR : 1 ≤ R) :
    ∃ k : ℕ, R ≤ (2 : ℝ) ^ k ∧ (k : ℝ) ≤ Real.logb 2 R + 1 := by
  let t := Real.logb 2 R
  have ht : 0 ≤ t := div_nonneg (Real.log_nonneg hR) (Real.log_nonneg (by norm_num))
  refine ⟨⌈t⌉₊, ?_, (Nat.ceil_lt_add_one ht).le⟩
  rw [← Real.rpow_natCast]
  exact (Real.logb_le_iff_le_rpow one_lt_two (zero_lt_one.trans_le hR)).1 (Nat.le_ceil t)

/-- Proposition 3.2: the bounds for each shell and its derivatives on balls. -/
theorem shell_growth {j : ShellSequence d} {A : ℝ} (hA : omegaRegWitness j gamma A)
    {R : ℝ} (hR : 1 ≤ R) (n : ℤ) :
    let B : Set (Vec d) := {x | vecNorm x < R}
    let W := A * Real.sqrt (2 + Real.logb 2 R + n.natAbs)
    (⨆ x : B, matrixOperatorNorm (j n x.1)) ≤ W * (3 : ℝ) ^ (gamma * (n : ℝ)) ∧
    (⨆ x : B, ShellField.matrixDerivativeNorm ((j n).deriv x.1)) ≤
      W * (3 : ℝ) ^ ((gamma - 1) * (n : ℝ)) ∧
    sSup (insert 0 {r : ℝ | ∃ x y : B, x ≠ y ∧
      r = ShellField.matrixDerivativeNorm ((j n).deriv x.1 - (j n).deriv y.1) /
        vecNorm (x.1 - y.1)}) ≤ W * (3 : ℝ) ^ ((gamma - 2) * (n : ℝ)) := by
  obtain ⟨k, hk, hklog⟩ := dyadic_radius hR
  let B : Set (Vec d) := {x | vecNorm x < R}
  let T : Set (Vec d) := {x | vecNorm x < (2 : ℝ) ^ k}
  let lift (x : B) : T := ⟨x.1, x.2.trans_le hk⟩
  let V := ⨆ x : T, matrixOperatorNorm (j n x.1)
  let D := ⨆ x : T, ShellField.matrixDerivativeNorm ((j n).deriv x.1)
  let Q (U : Set (Vec d)) := insert 0 {r : ℝ | ∃ x y : U, x ≠ y ∧
    r = ShellField.matrixDerivativeNorm ((j n).deriv x.1 - (j n).deriv y.1) /
      vecNorm (x.1 - y.1)}
  let L := sSup (Q T)
  have hv := ball_bddAbove (fun x => matrixOperatorNorm (j n x))
    (ShellField.continuous_matrixOperatorNorm.comp (j n).1.1.continuous) (R := (2 : ℝ) ^ k)
  have hd := ball_bddAbove (fun x => ShellField.matrixDerivativeNorm ((j n).deriv x))
    (ShellField.matrixDerivativeNorm_continuous.comp (j n).deriv.continuous) (R := (2 : ℝ) ^ k)
  have hl := derivLip_bddAbove (j n) ((2 : ℝ) ^ k)
  have hz : (0 : Vec d) ∈ T := by
    change vecNorm (0 : Vec d) < (2 : ℝ) ^ k
    rw [vecNorm_zero]
    positivity
  have hV : 0 ≤ V := (matrixOperatorNorm_nonneg _).trans (le_ciSup hv (⟨0, hz⟩ : T))
  have hD : 0 ≤ D := (ShellField.matrixDerivativeNorm_nonneg _).trans (le_ciSup hd (⟨0, hz⟩ : T))
  have hL : 0 ≤ L := le_csSup hl (Set.mem_insert _ _)
  let W := A * Real.sqrt (2 + Real.logb 2 R + n.natAbs)
  have hW : A * Real.sqrt (1 + (k : ℝ) + n.natAbs) ≤ W :=
    mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by linarith only [hklog])) hA.1
  have hsum : (3 : ℝ) ^ (-gamma * (n : ℝ)) *
      (V + (3 : ℝ) ^ n * D + (3 : ℝ) ^ (2 * n) * L) ≤ W :=
    (hA.2 k n).trans hW
  rw [neg_mul, Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 3), mul_comm, ← div_eq_mul_inv,
    div_le_iff₀ (by positivity)] at hsum
  have term_bound (v : ℝ) (i : ℤ)
      (h : (3 : ℝ) ^ (i * n) * v ≤ V + (3 : ℝ) ^ n * D + (3 : ℝ) ^ (2 * n) * L) :
      v ≤ W * (3 : ℝ) ^ ((gamma - (i : ℝ)) * (n : ℝ)) := by
    rw [sub_mul, Real.rpow_sub (by norm_num : (0 : ℝ) < 3), ← Int.cast_mul, Real.rpow_intCast,
      ← mul_div_assoc, le_div_iff₀ (by positivity), mul_comm]
    exact h.trans hsum
  let _ : Nonempty B := ⟨⟨0, by
    change vecNorm (0 : Vec d) < R
    rw [vecNorm_zero]
    exact zero_lt_one.trans_le hR⟩⟩
  have hsmallV : (⨆ x : B, matrixOperatorNorm (j n x.1)) ≤ V :=
    ciSup_le fun x => le_ciSup hv (lift x)
  have hsmallD : (⨆ x : B, ShellField.matrixDerivativeNorm ((j n).deriv x.1)) ≤ D :=
    ciSup_le fun x => le_ciSup hd (lift x)
  have hsmallL : sSup (Q B) ≤ L := by
    apply csSup_le (Set.insert_nonempty _ _)
    intro r hr
    apply le_csSup hl
    rcases hr with rfl | ⟨x, y, hxy, rfl⟩
    · exact Set.mem_insert _ _
    · exact Set.mem_insert_of_mem _ ⟨lift x, lift y,
        fun he => hxy (Subtype.ext (congrArg (fun z : T => z.1) he)), rfl⟩
  change _ ≤ W * _ ∧ _ ≤ W * _ ∧ sSup (Q B) ≤ W * _
  refine ⟨hsmallV.trans ?_, hsmallD.trans ?_, hsmallL.trans ?_⟩
  · have h := term_bound V 0 (by
      rw [zero_mul, zpow_zero, one_mul]
      exact (le_add_of_nonneg_right (by positivity)).trans (le_add_of_nonneg_right (by positivity)))
    simpa only [Int.cast_zero, sub_zero] using h
  · have h := term_bound D 1 (by
      rw [one_mul]
      exact (le_add_of_nonneg_left hV).trans (le_add_of_nonneg_right (by positivity)))
    simpa only [Int.cast_one] using h
  · exact term_bound L 2 (le_add_of_nonneg_left (by positivity))

/-- The order-zero and order-one shell estimates evaluated at a point of the ball. -/
theorem shell_value_deriv_bound {j : ShellSequence d} {A : ℝ} (hA : omegaRegWitness j gamma A)
    {R : ℝ} (hR : 1 ≤ R) (n : ℤ) {x : Vec d} (hx : vecNorm x < R) :
    let W := A * Real.sqrt (2 + Real.logb 2 R + n.natAbs)
    matrixOperatorNorm (j n x) ≤ W * (3 : ℝ) ^ (gamma * (n : ℝ)) ∧
    ShellField.matrixDerivativeNorm ((j n).deriv x) ≤ W * (3 : ℝ) ^ ((gamma - 1) * (n : ℝ)) := by
  have h := shell_growth hA hR n
  exact ⟨(le_ciSup (ball_bddAbove _ (ShellField.continuous_matrixOperatorNorm.comp
      (j n).1.1.continuous)) ⟨x, hx⟩).trans h.1,
    (le_ciSup (ball_bddAbove _ (ShellField.matrixDerivativeNorm_continuous.comp
      (j n).deriv.continuous)) ⟨x, hx⟩).trans h.2.1⟩

end SpontaneousStochasticity.Modulus
