module

public import SpontaneousStochasticity.Tiling.Defect
public import SpontaneousStochasticity.Tiling.Maximum
public import SpontaneousStochasticity.Tiling.Subadditivity
public import SpontaneousStochasticity.Tiling.Transpose
public import SpontaneousStochasticity.Tiling.MixedBlock

/-! # The single-cube conclusions of Lemma 4.4(i) -/

public section

namespace SpontaneousStochasticity.Tiling

open Homogenization (TriadicCube Vec vecNormSq scalarMatrix descendantsAverage)
open Homogenization.Book.Ch02
open SpontaneousStochasticity.CoarseObservables (relativeCoarseEllipticity)

/-- The single-cube defect at reference scalar one is bounded by the sum of
the two diagonal coarse-block norms. -/
theorem tiling_cubeDefect_crude {d : ℕ} [NeZero d] (Q : TriadicCube d)
    (a : TriadicCoeffFamily d) :
    normalizedBlockResponseMax Q a (scalarMatrix 1) ≤
      coarseBMatrixNorm Q a + coarseSigmaStarInvMatrixNorm Q a := by
  let s₁ : {r : ℝ // 0 < r} := ⟨1, zero_lt_one⟩
  let U := cubeDomain Q
  let b := a.coeffOn Q
  change normalizedBlockResponseMax Q a (scalarMatrix s₁) ≤ _
  obtain ⟨e, he, h | h⟩ := tiling_cubeDefect_attained_scalar Q a s₁
  · rw [h]
    simpa [s₁, coarseBMatrixNorm, coarseSigmaStarInvMatrixNorm] using
      tiling_unit_response_crude U b e he
  · rw [h]
    simpa [s₁, coarseBMatrixNorm, coarseSigmaStarInvMatrixNorm,
      tiling_b_transpose, tiling_sigmaInv_transpose] using
      tiling_unit_response_crude U b.transpose e he

/-- Lemma 4.6(i): the elementary bounds, subadditivity, and invariance under transposition. -/
theorem tiling_part_i {d : ℕ} [NeZero d] (Q : TriadicCube d)
    (a : TriadicCoeffFamily d) (s₀ : {r : ℝ // 0 < r}) :
    (∀ j : ℕ, normalizedBlockResponseMax Q a (scalarMatrix s₀) ≤
      descendantsAverage Q j (fun R => normalizedBlockResponseMax R a (scalarMatrix s₀))) ∧
    (∀ s : ℝ, 0 < s → normalizedBlockResponseMax Q a (scalarMatrix s₀) ≤
      (HomogenizationErrorOnCube Q s .infinity (.finite 2) a (scalarMatrix s₀)) ^ 2) ∧
    normalizedBlockResponseMax Q (tilingTransposeFamily a) (scalarMatrix s₀) =
      normalizedBlockResponseMax Q a (scalarMatrix s₀) ∧
    (∀ s : ℝ, relativeCoarseEllipticity Q (tilingTransposeFamily a) s s₀ =
      relativeCoarseEllipticity Q a s s₀) ∧
    (∀ e : Vec d, vecNormSq e = 1 →
      responseJ (cubeDomain Q) (a.coeffOn Q) ((Real.sqrt s₀)⁻¹ • e) (Real.sqrt s₀ • e) ≤
        normalizedBlockResponseMax Q a (scalarMatrix s₀)) ∧
    normalizedBlockResponseMax Q a (scalarMatrix s₀) =
      sSup {x | ∃ e : Vec d, vecNormSq e = 1 ∧
        (x = responseJ (cubeDomain Q) (a.coeffOn Q) ((Real.sqrt s₀)⁻¹ • e) (Real.sqrt s₀ • e) ∨
         x = responseJ (cubeDomain Q) (a.coeffOn Q).transpose
            ((Real.sqrt s₀)⁻¹ • e) (Real.sqrt s₀ • e))} ∧
    normalizedBlockResponseMax Q a (scalarMatrix 1) ≤
      coarseBMatrixNorm Q a + coarseSigmaStarInvMatrixNorm Q a := by
  exact ⟨fun j => cubeDefect_le_descendantsAverage Q j a (scalarMatrix s₀),
    fun _ hs => cubeDefect_le_multiscale_sq Q a s₀ hs,
    tiling_cubeDefect_transpose Q a s₀, fun s => tiling_Z_transpose Q a s s₀,
    tiling_matched_response_le_cubeDefect Q a s₀, tiling_cubeDefect_eq_scalar_sup Q a s₀,
    tiling_cubeDefect_crude Q a⟩

end SpontaneousStochasticity.Tiling
