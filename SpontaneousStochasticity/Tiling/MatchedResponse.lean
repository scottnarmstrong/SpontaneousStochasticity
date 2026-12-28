module

public import Homogenization.Book.Ch02.HomogenizationError
public import Homogenization.Ambient.ScalarMatrix
import Homogenization.Book.Ch02.Theorems.Quadraticity
import Homogenization.Book.Ch05.Theorems.Section57.HomogenizationErrorControl

/-! # The doubled response at matched scalar loads -/

public section

namespace SpontaneousStochasticity.Tiling

open Homogenization (Mat Vec TriadicCube vecNormSq vecNormSq_smul FullBlockVec ofFullBlockVec toFullBlockVec scalarMatrix)
open Homogenization.Book.Ch02
open Homogenization.Book.Ch05.Section57
open Homogenization.Book

/-- The normalized doubled response splits into a difference load for the
coefficient and a sum load for its transpose. -/
theorem tiling_matched_response {d : ℕ} [NeZero d] (U : Domain d) (a : CoeffOn U)
    (s₀ : {r : ℝ // 0 < r}) (e : FullBlockVec d) :
    doubledResponseJ U a
        (ofFullBlockVec ((constantFullBlockMatrixInvSqrt (scalarMatrix s₀)).mulVec e))
        (ofFullBlockVec ((constantFullBlockMatrixSqrt (scalarMatrix s₀)).mulVec e)) =
      (1 / 2 : ℝ) * responseJ U a
        ((Real.sqrt s₀)⁻¹ • ((ofFullBlockVec e).1 - (ofFullBlockVec e).2))
        (Real.sqrt s₀ • ((ofFullBlockVec e).1 - (ofFullBlockVec e).2)) +
      (1 / 2 : ℝ) * responseJ U a.transpose
        ((Real.sqrt s₀)⁻¹ • ((ofFullBlockVec e).1 + (ofFullBlockVec e).2))
        (Real.sqrt s₀ • ((ofFullBlockVec e).1 + (ofFullBlockVec e).2)) := by
  let r := Real.sqrt (s₀ : ℝ)
  let E := ofFullBlockVec e
  have hp :
      ofFullBlockVec ((constantFullBlockMatrixInvSqrt (scalarMatrix s₀)).mulVec e) =
        (r⁻¹ • E.1, r • E.2) := by
    rw [constantFullBlockMatrixInvSqrt_scalarMatrix_eq_scalarFullBlockInvSqrt s₀.property]
    apply Prod.ext
    · funext i
      simp [E, r, ofFullBlockVec, Matrix.mulVec_diagonal, Ch04.scalarFullBlockInvSqrtDiag]
    · funext i
      simp [E, r, ofFullBlockVec, Matrix.mulVec_diagonal, Ch04.scalarFullBlockInvSqrtDiag]
  have hq :
      ofFullBlockVec ((constantFullBlockMatrixSqrt (scalarMatrix s₀)).mulVec e) =
        (r • E.1, r⁻¹ • E.2) := by
    rw [constantFullBlockMatrixSqrt_scalarMatrix_eq_scalarFullBlockSqrt s₀.property]
    apply Prod.ext
    · funext i
      simp [E, r, ofFullBlockVec, Matrix.mulVec_diagonal, Ch05.Section56.scalarFullBlockSqrtDiag]
    · funext i
      simp [E, r, ofFullBlockVec, Matrix.mulVec_diagonal, Ch05.Section56.scalarFullBlockSqrtDiag]
  rw [hp, hq, (doubledResponseTheory U a).doubledResponseJ_eq_scalar]
  simp only [smul_sub, smul_add, add_comm (r⁻¹ • E.2), r, E]

/-- The matched scalar response is a value attained by a unit doubled load.
Changing the sign of the second component selects the two orientations. -/
theorem tiling_matched_response_mem {d : ℕ} [NeZero d] (Q : TriadicCube d)
    (a : TriadicCoeffFamily d) (s₀ : {r : ℝ // 0 < r}) (e : Vec d) (he : vecNormSq e = 1) :
    responseJ (cubeDomain Q) (a.coeffOn Q) ((Real.sqrt s₀)⁻¹ • e) (Real.sqrt s₀ • e) ∈
      normalizedBlockResponseValueSet Q a (scalarMatrix s₀) ∧
    responseJ (cubeDomain Q) (a.coeffOn Q).transpose
        ((Real.sqrt s₀)⁻¹ • e) (Real.sqrt s₀ • e) ∈
      normalizedBlockResponseValueSet Q a (scalarMatrix s₀) := by
  let c := (Real.sqrt 2)⁻¹
  let v := c • e
  have hc : c ^ 2 = 1 / 2 := by
    rw [show c = (Real.sqrt 2)⁻¹ from rfl, inv_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  have hn : vecNormSq v = 1 / 2 := by rw [show v = c • e from rfl, vecNormSq_smul, hc, he, mul_one]
  have hunit (w : Vec d) (hw : vecNormSq w = 1 / 2) :
      fullBlockVecNormSq (toFullBlockVec (v, w)) = 1 := by
    unfold fullBlockVecNormSq
    rw [Fintype.sum_sum_type]
    simp only [toFullBlockVec, vecNormSq, Homogenization.vecDot, pow_two] at hn hw ⊢
    rw [hn, hw]
    norm_num
  have hadd : v + v = Real.sqrt 2 • e := by
    rw [show v = c • e from rfl, ← add_smul]
    congr 1
    have hpos : 0 < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
    dsimp [c]
    field_simp [hpos.ne']
    nlinarith only [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]
  let U := cubeDomain Q
  let b := a.coeffOn Q
  have hscale (A : CoeffOn U) :
      responseJ U A ((Real.sqrt s₀)⁻¹ • (Real.sqrt 2 • e))
          (Real.sqrt s₀ • (Real.sqrt 2 • e)) =
        2 * responseJ U A ((Real.sqrt s₀)⁻¹ • e) (Real.sqrt s₀ • e) := by
    calc
      _ = responseJ U A (Real.sqrt 2 • ((Real.sqrt s₀)⁻¹ • e))
          (Real.sqrt 2 • (Real.sqrt s₀ • e)) := by
        simp only [smul_smul, mul_comm (Real.sqrt 2)]
      _ = _ := by
        rw [responseJ_smul, Real.sq_sqrt (by norm_num)]
  have hzero (A : CoeffOn U) : responseJ U A 0 0 = 0 := by
    simpa only [zero_smul, zero_pow (by decide : (2 : ℕ) ≠ 0), zero_mul] using
      (responseJ_smul (U := U) (a := A) (0 : ℝ) e e)
  constructor
  · have hnneg : vecNormSq (-v) = 1 / 2 := by
      rw [← neg_one_smul ℝ v, vecNormSq_smul, hn]
      norm_num
    refine ⟨toFullBlockVec (v, -v), hunit (-v) hnneg, ?_⟩
    change _ = doubledResponseJ U b _ _
    rw [tiling_matched_response]
    simp only [Homogenization.ofFullBlockVec_toFullBlockVec, sub_neg_eq_add, add_neg_cancel,
      hadd, smul_zero, hscale, hzero]
    ring
  · refine ⟨toFullBlockVec (v, v), hunit v hn, ?_⟩
    change _ = doubledResponseJ U b _ _
    rw [tiling_matched_response]
    simp only [Homogenization.ofFullBlockVec_toFullBlockVec, sub_self, hadd, smul_zero,
      hscale, hzero]
    change _ = (1 / 2 : ℝ) * 0 + (1 / 2 : ℝ) * (2 * responseJ U b.transpose _ _)
    ring

private theorem tiling_response_le_normSq_mul {d : ℕ} {U : Domain d}
    (a : CoeffOn U) (s₀ : {r : ℝ // 0 < r}) {M : ℝ}
    (hM : ∀ e : Vec d, vecNormSq e = 1 →
      responseJ U a ((Real.sqrt s₀)⁻¹ • e) (Real.sqrt s₀ • e) ≤ M) (e : Vec d) :
    responseJ U a ((Real.sqrt s₀)⁻¹ • e) (Real.sqrt s₀ • e) ≤ vecNormSq e * M := by
  by_cases h : e = 0
  · subst e
    simpa only [smul_zero, vecNormSq, Homogenization.vecDot, Pi.zero_apply, zero_mul,
      Finset.sum_const_zero, zero_pow (by decide : (2 : ℕ) ≠ 0)] using
      (responseJ_smul (U := U) (a := a) (0 : ℝ) 0 0).le
  · let c := Real.sqrt (vecNormSq e)
    have hne : c ≠ 0 := ne_of_gt (Real.sqrt_pos.2
      (lt_of_le_of_ne (Homogenization.vecNormSq_nonneg e)
        (Ne.symm (fun hv => h (Homogenization.vecNormSq_eq_zero hv)))))
    have hc : c ^ 2 = vecNormSq e := Real.sq_sqrt (Homogenization.vecNormSq_nonneg e)
    let v := c⁻¹ • e
    have hv : vecNormSq v = 1 := by
      rw [show v = c⁻¹ • e from rfl, vecNormSq_smul, inv_pow, ← hc]
      field_simp
    have hev : c • v = e := by
      rw [show v = c⁻¹ • e from rfl, smul_smul, mul_inv_cancel₀ hne, one_smul]
    calc
      _ = responseJ U a (c • ((Real.sqrt s₀)⁻¹ • v)) (c • (Real.sqrt s₀ • v)) := by
        rw [← hev]
        simp only [smul_smul, mul_comm c]
      _ = vecNormSq e * responseJ U a ((Real.sqrt s₀)⁻¹ • v) (Real.sqrt s₀ • v) := by
        rw [responseJ_smul, hc]
      _ ≤ _ := mul_le_mul_of_nonneg_left (hM v hv) (Homogenization.vecNormSq_nonneg e)

private theorem tiling_sum_sub_normSq {d : ℕ} (e : FullBlockVec d) :
    vecNormSq ((ofFullBlockVec e).1 - (ofFullBlockVec e).2) +
      vecNormSq ((ofFullBlockVec e).1 + (ofFullBlockVec e).2) = 2 * fullBlockVecNormSq e := by
  unfold fullBlockVecNormSq vecNormSq Homogenization.vecDot
  rw [Fintype.sum_sum_type, mul_add, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  simp only [ofFullBlockVec, Pi.add_apply, Pi.sub_apply]
  ring

/-- The single-cube defect bounds the response at each matched unit load. -/
theorem tiling_matched_response_le_cubeDefect {d : ℕ} [NeZero d] (Q : TriadicCube d)
    (a : TriadicCoeffFamily d) (s₀ : {r : ℝ // 0 < r}) (e : Vec d) (he : vecNormSq e = 1) :
    responseJ (cubeDomain Q) (a.coeffOn Q) ((Real.sqrt s₀)⁻¹ • e) (Real.sqrt s₀ • e) ≤
      normalizedBlockResponseMax Q a (scalarMatrix s₀) :=
  le_csSup
    (normalizedBlockResponseValueSet_bddAbove_of_mem_descendantsAtScale
      (Q := Q) (k := Q.scale) (a := a) (scalarMatrix s₀)
      (by simp [Homogenization.descendantsAtScale_self]))
    (tiling_matched_response_mem Q a s₀ e he).1

/-- The normalized doubled supremum equals the supremum of the two scalar
orientation responses on the unit sphere. -/
theorem tiling_cubeDefect_eq_scalar_sup {d : ℕ} [NeZero d] (Q : TriadicCube d)
    (a : TriadicCoeffFamily d) (s₀ : {r : ℝ // 0 < r}) :
    normalizedBlockResponseMax Q a (scalarMatrix s₀) =
      sSup {x | ∃ e : Vec d, vecNormSq e = 1 ∧
        (x = responseJ (cubeDomain Q) (a.coeffOn Q) ((Real.sqrt s₀)⁻¹ • e) (Real.sqrt s₀ • e) ∨
         x = responseJ (cubeDomain Q) (a.coeffOn Q).transpose
            ((Real.sqrt s₀)⁻¹ • e) (Real.sqrt s₀ • e))} := by
  let U := cubeDomain Q
  let b := a.coeffOn Q
  let J := fun (A : CoeffOn U) (e : Vec d) =>
    responseJ U A ((Real.sqrt s₀)⁻¹ • e) (Real.sqrt s₀ • e)
  let S := {x | ∃ e : Vec d, vecNormSq e = 1 ∧ (x = J b e ∨ x = J b.transpose e)}
  change normalizedBlockResponseMax Q a (scalarMatrix s₀) = sSup S
  have hsub : S ⊆ normalizedBlockResponseValueSet Q a (scalarMatrix s₀) := by
    rintro x ⟨e, he, rfl | rfl⟩
    · exact (tiling_matched_response_mem Q a s₀ e he).1
    · exact (tiling_matched_response_mem Q a s₀ e he).2
  have hB := normalizedBlockResponseValueSet_bddAbove_of_mem_descendantsAtScale
    (Q := Q) (R := Q) (k := Q.scale) (a := a) (scalarMatrix s₀)
    (by simp [Homogenization.descendantsAtScale_self])
  have hSB : BddAbove S := hB.mono hsub
  have hSne : S.Nonempty := by
    let i : Fin d := ⟨0, Nat.pos_of_ne_zero (NeZero.ne d)⟩
    let e : Vec d := Pi.single i 1
    have he : vecNormSq e = 1 := by simp [e, vecNormSq, Homogenization.vecDot, Pi.single_apply]
    exact ⟨J b e, e, he, Or.inl rfl⟩
  apply le_antisymm
  · refine csSup_le (normalizedBlockResponseValueSet_nonempty Q a _) ?_
    rintro x ⟨e, he, rfl⟩
    rw [tiling_matched_response]
    let f := (ofFullBlockVec e).1 - (ofFullBlockVec e).2
    let g := (ofFullBlockVec e).1 + (ofFullBlockVec e).2
    change (1 / 2 : ℝ) * J b f + (1 / 2 : ℝ) * J b.transpose g ≤ sSup S
    have hF : J b f ≤ vecNormSq f * sSup S :=
      tiling_response_le_normSq_mul b s₀
        (fun v hv => le_csSup hSB ⟨v, hv, Or.inl rfl⟩) f
    have hG : J b.transpose g ≤ vecNormSq g * sSup S :=
      tiling_response_le_normSq_mul b.transpose s₀
        (fun v hv => le_csSup hSB ⟨v, hv, Or.inr rfl⟩) g
    have hsum : vecNormSq f + vecNormSq g = 2 := by
      simpa only [he, mul_one] using tiling_sum_sub_normSq e
    calc
      _ ≤ (1 / 2 : ℝ) * (vecNormSq f * sSup S) + (1 / 2 : ℝ) * (vecNormSq g * sSup S) :=
        add_le_add (mul_le_mul_of_nonneg_left hF (by norm_num))
          (mul_le_mul_of_nonneg_left hG (by norm_num))
      _ = (1 / 2 : ℝ) * (vecNormSq f + vecNormSq g) * sSup S := by ring
      _ = _ := by rw [hsum]; ring
  · exact csSup_le hSne (fun _ hx => le_csSup hB (hsub hx))

end SpontaneousStochasticity.Tiling
