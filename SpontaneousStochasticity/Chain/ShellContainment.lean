module

public import SpontaneousStochasticity.Chain.ShellSize
public import SpontaneousStochasticity.Chain.Cover
import Algsuperdiff.Section5.Support.ZeroTraceSupNorm
import SpontaneousStochasticity.Classical.CubeGeometry

/-! # The larger cube controls the derivative norms on a contained cube -/

public section

namespace SpontaneousStochasticity.Chain

open Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3.Provider.Stream
open Algsuperdiff.Section5.Support

variable {d : ℕ}

/-- The two representations of the open triadic cube agree. -/
theorem chain_cubeSetAt_eq_openCube (y : Vec d) (l : ℤ) :
    cubeSetAt y l = openCube y ((3 : ℝ) ^ l) := by
  rw [cubeSetAt_eq_ball,
    Classical.openCube_eq_supBall y (by positivity : 0 < (3 : ℝ) ^ l)]
  congr 1
  ring

/-- Each of the unweighted derivative norms is monotone under containment,
even when the two cubes have different centers. -/
theorem chainShellSize_le_of_cube_subset {m l : ℤ} {y z : Vec d}
    (h : openCube y ((3 : ℝ) ^ m) ⊆ openCube z ((3 : ℝ) ^ l)) (u : ShellField d) :
    chainShellSize m y u ≤ chainShellSize l z u := by
  have hs : cubeSetAt y m ⊆ cubeSetAt z l := by
    simpa only [chain_cubeSetAt_eq_openCube] using h
  have hpt (x : Vec d) (hx : x ∈ openCubeSet (originCube d m)) :
      x + y - z ∈ openCubeSet (originCube d l) := by
    apply mem_cubeSetAt_iff.mp
    apply hs
    exact ⟨x, hx, add_comm _ _⟩
  rw [chainShellSize, chainShellSize]
  apply add_le_add
  · apply localCubeDerivNorm_le_of_forall _ _ (localCubeDerivNorm_nonneg _ _)
    intro x hx
    have hq := matrixDerivativeNorm_deriv_le_localCubeDerivNorm l
      (ShellField.translate z u) (hpt x hx)
    simpa only [ShellField.translate_deriv, sub_add_cancel] using hq
  · apply localCubeSecondDerivNorm_le_of_forall _ _ (localCubeSecondDerivNorm_nonneg _ _)
    intro x hx
    have hq := matrixSecondDerivativeNorm_secondDeriv_le_localCubeSecondDerivNorm l
      (ShellField.translate z u) (hpt x hx)
    simpa only [ShellField.translate_secondDeriv, sub_add_cancel] using hq

end SpontaneousStochasticity.Chain
