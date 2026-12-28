module

public import Homogenization.Deterministic.WeakNormInterfaces.Definitions
public import Homogenization.Book.Ch02.Dilation
import Homogenization.Book.Ch02.Theorems.Dilation

/-!
# Dilation of the normalized gradient seminorm

A triadic dilation maps every descendant at a fixed depth to a descendant
at the same depth. Both the depth weight and the normalized block average
are preserved.
-/

public section

namespace SpontaneousStochasticity.Affine

open Homogenization Homogenization.Book

variable {d : ℕ}

private theorem cube_average_vec_eq_public_average (Q : TriadicCube d) (F : Vec d → Vec d) :
    cubeAverageVec Q F = Ch02.averageVec (Ch02.cubeDomain Q) F := by
  funext i
  simp only [cubeAverageVec, cubeAverage, Ch02.averageVec, Ch02.average, Ch02.cubeDomain_coe,
    ← volume_openCubeSet_eq_volume_cubeSet, ← volume_cubeSet_toReal,
    setIntegral_cubeSet_eq_setIntegral_openCubeSet]

private theorem affine_descendants_average_dilate (k : ℤ) (Q : TriadicCube d) (j : ℕ)
    (F : TriadicCube d → ℝ) :
    descendantsAverage (Ch02.dilateCube k Q) j F =
      descendantsAverage Q j (fun R => F (Ch02.dilateCube k R)) := by
  classical
  dsimp only [descendantsAverage]
  rw [Ch02.descendantsAtDepth_dilateCube,
    Finset.card_image_of_injective _ (Ch02.dilateCube_injective k)]
  rw [Finset.sum_image]
  intro R _ S _ hRS
  exact Ch02.dilateCube_injective k hRS

/-- The scale-normalized negative gradient seminorm is invariant under triadic
dilation when the function is divided by the dilation factor. In gradient
coordinates this is the pullback of the vector field alone. -/
theorem affine_negative_besov_dilate (k : ℤ) (Q : TriadicCube d) (s : ℝ)
    (F : Vec d → Vec d) :
    cubeBesovNegativeVectorSeminormTwo (Ch02.dilateCube k Q) s (F ∘ Ch02.undilateVec k) =
      cubeBesovNegativeVectorSeminormTwo Q s F := by
  have hd (j : ℕ) :
      cubeBesovNegativeVectorDepthAverage (Ch02.dilateCube k Q) (F ∘ Ch02.undilateVec k) j =
        cubeBesovNegativeVectorDepthAverage Q F j := by
    unfold cubeBesovNegativeVectorDepthAverage
    rw [affine_descendants_average_dilate]
    congr 1
    funext R
    rw [cube_average_vec_eq_public_average, cube_average_vec_eq_public_average]
    exact congrArg vecNormSq (Ch02.averageVec_dilate_comp_undilate k R F)
  unfold cubeBesovNegativeVectorSeminormTwo
  congr 1
  funext n
  unfold cubeBesovNegativeVectorPartialSeminormTwo cubeBesovNegativeVectorDepthSeminorm
  simp only [hd]

end SpontaneousStochasticity.Affine
