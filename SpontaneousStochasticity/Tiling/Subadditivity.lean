module

public import Homogenization.Besov.Basic
public import Homogenization.Book.Ch02.HomogenizationError
import Homogenization.Book.Ch02.Theorems.HomogenizationError.ResponseBounds

/-! # Subadditivity of the single-cube defect

Ported from CoarseGraining@310d1a6bab3ba2d398cdaffec32f3c9d4b5a24be:
Homogenization/Book/Ch02/Theorems/HomogenizationError/ResponseBounds.lean.
The proof follows
`normalizedBlockResponseMax_le_maxDescendantNormalizedBlockResponseAtScale_of_le`
up to its estimate by the tile average.
-/

public section

namespace SpontaneousStochasticity.Tiling

open Homogenization (TriadicCube Mat ofFullBlockVec descendantsAtScale descendantsAtDepth
  descendantsAverage descendantsAverage_add descendantsAverage_smul
  descendantsAverage_le_descendantsAverage descendantsAtScale_eq_descendantsAtDepth)
open Homogenization.Book.Ch02

/-- Lemma 4.6(i), subadditivity over all descendants at a fixed depth. -/
theorem cubeDefect_le_descendantsAverage {d : ℕ} [NeZero d] (Q : TriadicCube d)
    (j : ℕ) (a : TriadicCoeffFamily d) (a₀ : Mat d) :
    normalizedBlockResponseMax Q a a₀ ≤ descendantsAverage Q j (fun R => normalizedBlockResponseMax R a a₀) := by
  let k := Q.scale - (j : ℤ)
  have hk : k ≤ Q.scale := sub_le_self _ (Int.natCast_nonneg j)
  have hdepth : descendantsAtScale Q k = descendantsAtDepth Q j := by
    rw [descendantsAtScale_eq_descendantsAtDepth Q hk]
    congr 1
    dsimp [k]
    omega
  classical
  let Pcell : DomainPartition (cubeDomain Q) := descendantsDomainPartition Q j
  have hcell :
      ∀ i : Pcell.Cell, CoeffOn.RestrictsTo (a.coeffOn Q) (a.coeffOn i.1) := by
    intro i
    have hiScale : i.1 ∈ descendantsAtScale Q k := by
      rw [hdepth]
      exact i.2
    exact a.restrictsTo_descendant hk hiScale
  unfold normalizedBlockResponseMax
  refine csSup_le (normalizedBlockResponseValueSet_nonempty Q a a₀) ?_
  rintro x ⟨e, he, rfl⟩
  let P := ofFullBlockVec (Matrix.mulVec (constantFullBlockMatrixInvSqrt a₀) e)
  let Q' := ofFullBlockVec (Matrix.mulVec (constantFullBlockMatrixSqrt a₀) e)
  let F : TriadicCube d → ℝ := fun R =>
    responseJ (cubeDomain R) (a.coeffOn R) (P.1 - Q'.2) (Q'.1 - P.2)
  let G : TriadicCube d → ℝ := fun R =>
    responseJ (cubeDomain R) (a.coeffOn R).transpose (Q'.2 + P.1) (Q'.1 + P.2)
  have hrespF :
      responseJ (cubeDomain Q) (a.coeffOn Q) (P.1 - Q'.2) (Q'.1 - P.2) ≤
        descendantsAverage Q j F := by
    have hsub :=
      (responseSubadditivityAndScalingTheory (cubeDomain Q) (a.coeffOn Q)).responseJ_subadditive
        Pcell (fun i : Pcell.Cell => a.coeffOn i.1) hcell
        (P.1 - Q'.2) (Q'.1 - P.2)
    calc
      responseJ (cubeDomain Q) (a.coeffOn Q) (P.1 - Q'.2) (Q'.1 - P.2)
          ≤ Pcell.weightedAverage
              (fun i : Pcell.Cell =>
                responseJ (cubeDomain i.1) (a.coeffOn i.1)
                  (P.1 - Q'.2) (Q'.1 - P.2)) := by
            simpa [Pcell, descendantsDomainPartition] using hsub
      _ = descendantsAverage Q j F := by
            simpa [Pcell, F] using
              descendantsDomainPartition_weightedAverage Q j F
  have hrespG :
      responseJ (cubeDomain Q) (a.coeffOn Q).transpose (Q'.2 + P.1) (Q'.1 + P.2) ≤
        descendantsAverage Q j G := by
    have hcellT :
        ∀ i : Pcell.Cell,
          CoeffOn.RestrictsTo (a.coeffOn Q).transpose (a.coeffOn i.1).transpose :=
      fun i => (hcell i).transpose
    have hsub :=
      (responseSubadditivityAndScalingTheory (cubeDomain Q)
          (a.coeffOn Q).transpose).responseJ_subadditive
        Pcell (fun i : Pcell.Cell => (a.coeffOn i.1).transpose) hcellT
        (Q'.2 + P.1) (Q'.1 + P.2)
    calc
      responseJ (cubeDomain Q) (a.coeffOn Q).transpose (Q'.2 + P.1) (Q'.1 + P.2)
          ≤ Pcell.weightedAverage
              (fun i : Pcell.Cell =>
                responseJ (cubeDomain i.1) (a.coeffOn i.1).transpose
                  (Q'.2 + P.1) (Q'.1 + P.2)) := by
            simpa [Pcell, descendantsDomainPartition] using hsub
      _ = descendantsAverage Q j G := by
            simpa [Pcell, G] using
              descendantsDomainPartition_weightedAverage Q j G
  have hcombine :
      (1 / 2 : ℝ) * descendantsAverage Q j F +
          (1 / 2 : ℝ) * descendantsAverage Q j G =
        descendantsAverage Q j (fun R => (1 / 2 : ℝ) * F R + (1 / 2 : ℝ) * G R) := by
    calc
      (1 / 2 : ℝ) * descendantsAverage Q j F +
          (1 / 2 : ℝ) * descendantsAverage Q j G =
          descendantsAverage Q j (fun R => (1 / 2 : ℝ) * F R) +
            descendantsAverage Q j (fun R => (1 / 2 : ℝ) * G R) := by
            rw [descendantsAverage_smul, descendantsAverage_smul]
      _ = descendantsAverage Q j
          (fun R => (1 / 2 : ℝ) * F R + (1 / 2 : ℝ) * G R) := by
            symm
            exact descendantsAverage_add Q j
              (fun R => (1 / 2 : ℝ) * F R)
              (fun R => (1 / 2 : ℝ) * G R)
  have hresp :
      doubledResponseJ (cubeDomain Q) (a.coeffOn Q) P Q' ≤
        descendantsAverage Q j
          (fun R => (1 / 2 : ℝ) * F R + (1 / 2 : ℝ) * G R) := by
    calc
      doubledResponseJ (cubeDomain Q) (a.coeffOn Q) P Q' =
          (1 / 2 : ℝ) *
              responseJ (cubeDomain Q) (a.coeffOn Q)
                (P.1 - Q'.2) (Q'.1 - P.2) +
            (1 / 2 : ℝ) *
              responseJ (cubeDomain Q) (a.coeffOn Q).transpose
                (Q'.2 + P.1) (Q'.1 + P.2) := by
            simpa [P, Q'] using
              (doubledResponseTheory (cubeDomain Q) (a.coeffOn Q)).doubledResponseJ_eq_scalar
                P.1 Q'.2 P.2 Q'.1
      _ ≤ (1 / 2 : ℝ) * descendantsAverage Q j F +
            (1 / 2 : ℝ) * descendantsAverage Q j G := by
            exact add_le_add (mul_le_mul_of_nonneg_left hrespF (by norm_num))
              (mul_le_mul_of_nonneg_left hrespG (by norm_num))
      _ = descendantsAverage Q j
          (fun R => (1 / 2 : ℝ) * F R + (1 / 2 : ℝ) * G R) := hcombine
  have hpointwise :
      ∀ R ∈ descendantsAtDepth Q j,
        (1 / 2 : ℝ) * F R + (1 / 2 : ℝ) * G R ≤
          normalizedBlockResponseMax R a a₀ := by
    intro R hRdepth
    have hRk : R ∈ descendantsAtScale Q k := by
      rwa [hdepth]
    have hmem :
        (1 / 2 : ℝ) * F R + (1 / 2 : ℝ) * G R ∈
          normalizedBlockResponseValueSet R a a₀ := by
      refine ⟨e, he, ?_⟩
      dsimp [F, G, P, Q']
      exact
        ((doubledResponseTheory (cubeDomain R) (a.coeffOn R)).doubledResponseJ_eq_scalar
          P.1 Q'.2 P.2 Q'.1).symm
    unfold normalizedBlockResponseMax
    exact le_csSup
      (normalizedBlockResponseValueSet_bddAbove_of_mem_descendantsAtScale
        (a := a) (Q := Q) (R := R) (k := k) a₀ hRk)
      hmem
  have havg :
      descendantsAverage Q j
          (fun R => (1 / 2 : ℝ) * F R + (1 / 2 : ℝ) * G R) ≤
        descendantsAverage Q j (fun R => normalizedBlockResponseMax R a a₀) :=
    descendantsAverage_le_descendantsAverage Q j hpointwise
  exact hresp.trans havg

end SpontaneousStochasticity.Tiling
