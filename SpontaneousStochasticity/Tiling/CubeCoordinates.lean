module

public import SpontaneousStochasticity.Statements.Defs.TriadicCube
public import Homogenization.Book.Ch02.MultiscaleEllipticity
public import Homogenization.Geometry.TriadicCubeTranslation
import SpontaneousStochasticity.ZeroTraceNegativeNorm.CubeTransport

/-! # Open cubes in the translated coordinates of the tiling -/

public section

namespace SpontaneousStochasticity.Tiling

open Homogenization (Vec TriadicCube translateSet originCube triadicCubeShift cubeScaleFactor
  translateSet_translateSet cubeScaleFactor_originCube)
open Homogenization.Book.Ch02 (Domain cubeDomain cubeDomain_coe)
open SpontaneousStochasticity.ZeroTraceNegativeNorm
  (openCube_eq_translateSet_originCube openCube_eq_openCubeSet_triadic)

/-- The Book cube at the origin represents an arbitrary translated source cube
after adding the center. -/
theorem tiling_translate_cubeDomain {d : ℕ} (Q : TriadicCube d) (z : Vec d) :
    translateSet z ((cubeDomain Q : Domain d) : Set (Vec d)) =
      openCube (triadicCubeShift Q + z) (cubeScaleFactor Q) := by
  rw [cubeDomain_coe, ← openCube_eq_openCubeSet_triadic, Homogenization.cubeScaleFactor,
    openCube_eq_translateSet_originCube, translateSet_translateSet,
    ← openCube_eq_translateSet_originCube]

/-- At the origin and positive integer scales the cube domain has the
triadic cube as its carrier. -/
theorem tiling_cubeDomain_origin_eq_triadicCube (d : ℕ) (M : ℕ+) :
    ((cubeDomain (originCube d (M : ℕ)) : Domain d) : Set (Vec d)) =
      (triadicCube d M : Set (Vec d)) := by
  rw [cubeDomain_coe, ← openCube_eq_openCubeSet_triadic, cubeScaleFactor_originCube, zpow_natCast]
  change openCube (triadicCubeShift (originCube d (M : ℕ))) ((3 : ℝ) ^ (M : ℕ)) =
    openCube 0 ((3 : ℝ) ^ (M : ℕ))
  congr 1
  funext i
  simp [triadicCubeShift, originCube]

end SpontaneousStochasticity.Tiling
