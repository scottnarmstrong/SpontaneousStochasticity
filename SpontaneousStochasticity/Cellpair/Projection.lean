module

public import SpontaneousStochasticity.Statements.Defs.TriadicCube
public import Homogenization.Deterministic.ConstantCoefficientDirichletBesov.StandardProjectionVector
import SpontaneousStochasticity.Ergodic.Triadic

/-! # Triadic cell averages on the open-cube carrier -/

public section

namespace SpontaneousStochasticity.Cellpair

open Homogenization MeasureTheory

/-- The centered triadic domain is the open realization of the
coarse-graining cube at the same scale. -/
theorem triadicCube_eq_cellpair_openCubeSet (d : ℕ) (M : ℕ+) :
    (SpontaneousStochasticity.triadicCube d M : Set (Vec d)) =
      openCubeSet (originCube d (M : ℕ)) := by
  rw [Ergodic.triadic_openCubeSet_eq_openCube, cubeScaleFactor_originCube, zpow_natCast]
  rw [show triadicCubeShift (originCube d (M : ℕ)) = 0 by
    funext i
    simp [triadicCubeShift, originCube]]
  rfl

/-- Up to a null set of faces, the open descendants partition the open
parent cube. The depth `n` corresponds to the level `Q.scale - n`. -/
theorem ae_eq_openCubeSet_iUnion_cellpair_descendants {d : ℕ}
    (Q : Homogenization.TriadicCube d) (n : ℕ) :
    openCubeSet Q =ᵐ[(volume : Measure (Vec d))]
      ⋃ R ∈ (descendantsAtDepth Q n : Set (Homogenization.TriadicCube d)), openCubeSet R := by
  have hfaces := ae_all_iff.2 (fun R : Homogenization.TriadicCube d =>
    cubeSet_ae_eq_openCubeSet R)
  refine (cubeSet_ae_eq_openCubeSet Q).symm.trans ?_
  rw [cubeSet_eq_iUnion_descendantsAtDepth Q n]
  filter_upwards [hfaces] with x hx
  simp only [Set.mem_iUnion, hx]

/-- At every point of an open descendant the standard projection is the
vector average over that descendant, using ordinary Lebesgue measure. -/
theorem cubeProjectionVec_eq_openCell_average {d : ℕ}
    {Q R : Homogenization.TriadicCube d} {n : ℕ}
    (hR : R ∈ descendantsAtDepth Q n) (F : Vec d → Vec d)
    {x : Vec d} (hx : x ∈ openCubeSet R) :
    cubeProjectionVec Q n F x = volumeAverageVec (openCubeSet R) F := by
  rw [cubeProjectionVec_eq_cubeAverageVec_of_mem_descendantsAtDepth F hR
    (openCubeSet_subset_cubeSet R hx)]
  funext i
  change (cubeVolume R)⁻¹ * (∫ y in cubeSet R, F y i) =
    (volume (openCubeSet R)).toReal⁻¹ * (∫ y in openCubeSet R, F y i)
  rw [volume_openCubeSet_toReal, setIntegral_cubeSet_eq_setIntegral_openCubeSet]

end SpontaneousStochasticity.Cellpair
