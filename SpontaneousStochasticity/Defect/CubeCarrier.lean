module

public import SpontaneousStochasticity.Defect.Class
public import SpontaneousStochasticity.Tiling.CubeCoordinates
public import SpontaneousStochasticity.Ergodic.ShellStationarity

/-! # The translated fixed-cutoff coefficient on the source cubes -/

public section

namespace SpontaneousStochasticity.Defect

open Homogenization (Mat Vec originCube translateSet triadicCubeShift cubeScaleFactor)
open Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions (ShellField)
open MeasureTheory Grad

/-- At every descendant of the recentered cube, the field in the defect
is the original realization evaluated at the corresponding translated
point. At the root the transported carrier is the open cube. -/
theorem finiteCutoff_shifted_openCube_carrier {d : ℕ}
    {P : ProbabilityMeasure (ShellSequence d)} {κ : ShellSequence d → Vec d → Mat d} {ρ : ℝ}
    (hκ : Blocks.IsStationarySkewField P κ ρ) (ν : {v : ℝ // 0 < v})
    (m : ℤ) (z : Vec d) (ω : ShellSequence d) :
    let Q := originCube d m
    let F := finiteRangeCoeffFamily hκ ν (ShellField.translateSequence z ω)
    translateSet z ((cubeDomain Q : Domain d) : Set (Vec d)) = openCube z ((3 : ℝ) ^ m) ∧
      ∀ R x, (F.coeffOn R).toCoeffField x = ν.1 • (1 : Mat d) + κ ω (x + z) := by
  intro Q F
  constructor
  · have hshift : triadicCubeShift Q = 0 := by
      funext i
      simp [Q, triadicCubeShift, originCube]
    rw [Tiling.tiling_translate_cubeDomain, hshift, zero_add]
    rw [Homogenization.cubeScaleFactor_originCube]
  · intro R x
    change ν.1 • (1 : Mat d) + κ (ShellField.translateSequence z ω) x =
      ν.1 • (1 : Mat d) + κ ω (x + z)
    rw [hκ.2.2.2.1]

/-- At positive integer scale the translated root is a translate of the
triadic cube. -/
theorem finiteCutoff_shifted_triadicCube_carrier (d : ℕ) (m : ℕ+) (z : Vec d) :
    translateSet z ((cubeDomain (originCube d (m : ℕ)) : Domain d) : Set (Vec d)) =
      translateSet z (triadicCube d m : Set (Vec d)) := by
  rw [Tiling.tiling_cubeDomain_origin_eq_triadicCube]

end SpontaneousStochasticity.Defect
