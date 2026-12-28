module

public import SpontaneousStochasticity.Tiling.MatchedResponse
import Homogenization.Book.Ch02.Theorems.MatrixExtractionProofs
import Homogenization.Book.Ch02.Theorems.HomogenizationError.ResponseBounds
import Mathlib.Topology.Order.Compact

/-! # Attainment of the normalized one-cube maximum -/

public section

namespace SpontaneousStochasticity.Tiling

open Homogenization (TriadicCube Vec vecNormSq vecDot matVecMul scalarMatrix)
open Homogenization.Book.Ch02
open scoped RealInnerProductSpace

private theorem tiling_unitSphere_isCompact (d : ℕ) :
    IsCompact {e : Vec d | vecNormSq e = 1} := by
  let S := Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1
  have hn (z : EuclideanSpace ℝ (Fin d)) : vecNormSq (WithLp.ofLp z) = ‖z‖ ^ 2 := by
    calc
      vecNormSq (WithLp.ofLp z) = ⟪z, z⟫ := by
        rw [EuclideanSpace.inner_eq_star_dotProduct]
        simp [vecNormSq, vecDot, dotProduct]
      _ = _ := real_inner_self_eq_norm_sq z
  have he : WithLp.ofLp '' S = {e : Vec d | vecNormSq e = 1} := by
    ext x
    constructor
    · rintro ⟨z, hz, rfl⟩
      have hz' : ‖z‖ = 1 := by simpa [S, Metric.mem_sphere, dist_zero_right] using hz
      simp only [Set.mem_ofPred_eq, hn, hz', one_pow]
    · intro hx
      let z : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 x
      have h : ‖z‖ ^ 2 = 1 ^ 2 := by
        rw [← hn, one_pow]
        exact hx
      refine ⟨z, ?_, rfl⟩
      change dist z 0 = 1
      rw [dist_zero_right]
      exact (sq_eq_sq₀ (norm_nonneg z) zero_le_one).mp h
  rw [← he]
  exact (isCompact_sphere _ _).image (PiLp.continuous_ofLp 2 _)

/-- The scalar orientation supremum in the cube defect formula is attained
by a unit direction for the coefficient or its transpose. -/
theorem tiling_cubeDefect_attained_scalar {d : ℕ} [NeZero d] (Q : TriadicCube d)
    (a : TriadicCoeffFamily d) (s₀ : {r : ℝ // 0 < r}) :
    ∃ e : Vec d, vecNormSq e = 1 ∧
      (normalizedBlockResponseMax Q a (scalarMatrix s₀) =
        responseJ (cubeDomain Q) (a.coeffOn Q) ((Real.sqrt s₀)⁻¹ • e) (Real.sqrt s₀ • e) ∨
       normalizedBlockResponseMax Q a (scalarMatrix s₀) =
        responseJ (cubeDomain Q) (a.coeffOn Q).transpose
          ((Real.sqrt s₀)⁻¹ • e) (Real.sqrt s₀ • e)) := by
  let U := cubeDomain Q
  let b := a.coeffOn Q
  let J := fun (A : CoeffOn U) (e : Vec d) =>
    responseJ U A ((Real.sqrt s₀)⁻¹ • e) (Real.sqrt s₀ • e)
  let T := {e : Vec d | vecNormSq e = 1}
  let S := {x | ∃ e : Vec d, vecNormSq e = 1 ∧ (x = J b e ∨ x = J b.transpose e)}
  have hJ (A : CoeffOn U) : Continuous (J A) := by
    simp only [J, responseJ_eq_coarseMatrices_formula_canonical, vecDot]
    unfold matVecMul
    fun_prop
  have hS : S = J b '' T ∪ J b.transpose '' T := by
    ext x
    change (∃ e, vecNormSq e = 1 ∧ (x = J b e ∨ x = J b.transpose e)) ↔ _
    constructor
    · rintro ⟨e, he, rfl | rfl⟩
      · exact Or.inl ⟨e, he, rfl⟩
      · exact Or.inr ⟨e, he, rfl⟩
    · rintro (⟨e, he, rfl⟩ | ⟨e, he, rfl⟩)
      · exact ⟨e, he, Or.inl rfl⟩
      · exact ⟨e, he, Or.inr rfl⟩
  have hT := tiling_unitSphere_isCompact d
  have hC : IsCompact S := by rw [hS]; exact (hT.image (hJ b)).union (hT.image (hJ b.transpose))
  have hne : S.Nonempty := by
    let i : Fin d := ⟨0, Nat.pos_of_ne_zero (NeZero.ne d)⟩
    let e : Vec d := Pi.single i 1
    have he : vecNormSq e = 1 := by simp [e, vecNormSq, vecDot, Pi.single_apply]
    exact ⟨J b e, e, he, Or.inl rfl⟩
  have h := (hC.isGreatest_sSup hne).1
  rw [tiling_cubeDefect_eq_scalar_sup]
  exact h

/-- The normalized response value set has the cube defect as its greatest value. -/
theorem tiling_cubeDefect_isGreatest {d : ℕ} [NeZero d] (Q : TriadicCube d)
    (a : TriadicCoeffFamily d) (s₀ : {r : ℝ // 0 < r}) :
    IsGreatest (normalizedBlockResponseValueSet Q a (scalarMatrix s₀))
      (normalizedBlockResponseMax Q a (scalarMatrix s₀)) := by
  have hB := normalizedBlockResponseValueSet_bddAbove_of_mem_descendantsAtScale
    (Q := Q) (R := Q) (k := Q.scale) (a := a) (scalarMatrix s₀)
    (by simp [Homogenization.descendantsAtScale_self])
  refine ⟨?_, fun _ hx => le_csSup hB hx⟩
  obtain ⟨e, he, h | h⟩ := tiling_cubeDefect_attained_scalar Q a s₀
  · rw [h]
    exact (tiling_matched_response_mem Q a s₀ e he).1
  · rw [h]
    exact (tiling_matched_response_mem Q a s₀ e he).2

end SpontaneousStochasticity.Tiling
