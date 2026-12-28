module

public import SpontaneousStochasticity.Grad.SkewCoefficientLaw
public import Homogenization.Book.Ch04.AnnealedDefinitions
public import Homogenization.Book.Ch04.Theorems.Expectations
import Homogenization.CoarseGraining.Translation
import Homogenization.Geometry.TriadicCubeTranslation
import Homogenization.Probability.RandomField

/-! # Translation invariance of the annealed observables

Real spatial shifts preserve the induced coefficient law. Consequently
the expectations on a translated cube agree with those on the original
cube, including for cubes at negative triadic scales.
-/

public section

namespace SpontaneousStochasticity.Grad

open Homogenization Homogenization.Book Homogenization.Book.Ch04 MeasureTheory

variable {d : ℕ} {gamma cstar : ℝ} {P : ProbabilityMeasure (ShellSequence d)}

private theorem skewLaw_integral_translate (hP : ShellLaw d gamma cstar P)
    {κ : ShellSequence d → Vec d → Mat d} {ρ : ℝ} (hκ : Blocks.IsStationarySkewField P κ ρ)
    (ν : ℝ) (z : Vec d) (f : RegCoeffField d → ℝ)
    (hf : AEStronglyMeasurable f (shellSkewCoeffLaw P ν hκ)) :
    ∫ a, f (translateReg z a) ∂(shellSkewCoeffLaw P ν hκ) =
      ∫ a, f a ∂(shellSkewCoeffLaw P ν hκ) :=
  integral_comp_eq_of_map_eq (measurable_translateReg z)
    (shellSkewCoeffLaw_stationary hP ν hκ z) f hf

theorem shell_expectedResponse_translated_cube (hP : ShellLaw d gamma cstar P)
    {κ : ShellSequence d → Vec d → Mat d} {ρ : ℝ} (hκ : Blocks.IsStationarySkewField P κ ρ)
    (ν : ℝ) (hν : 0 < ν) (Q : TriadicCube d) (z p q : Vec d) :
    let μ := shellSkewCoeffLaw P ν hκ
    (∫ a : RegCoeffField d, ResponseJ (translateSet z (cubeSet Q)) p q a.toFun ∂μ) =
      expectedResponseJCubeSet μ Q p q := by
  have hd : 2 ≤ d := by
    obtain ⟨h, _, _, _, _, _⟩ := hP
    exact h.dimension
  let : NeZero d := ⟨by omega⟩
  let μ := shellSkewCoeffLaw P ν hκ
  let f := restrictionResponseJObservableCubeSet Q p q
  have hf : AEStronglyMeasurable f μ :=
    (shellSkewCoeffLaw_carrier ν hν hκ).aestronglyMeasurable_restrictionResponseJObservableCubeSet Q p q
  change _ = ∫ a, f a ∂μ
  simp only [ResponseJ_translateSet_eq_translateCoeffField]
  exact skewLaw_integral_translate hP hκ ν z f hf

theorem shell_expectedResponse_cube_eq_origin (hP : ShellLaw d gamma cstar P)
    {κ : ShellSequence d → Vec d → Mat d} {ρ : ℝ} (hκ : Blocks.IsStationarySkewField P κ ρ)
    (ν : ℝ) (hν : 0 < ν) (Q : TriadicCube d) (p q : Vec d) :
    let μ := shellSkewCoeffLaw P ν hκ
    expectedResponseJCubeSet μ Q p q = expectedResponseJCubeSet μ (originCube d Q.scale) p q := by
  change (∫ a : RegCoeffField d, ResponseJ (cubeSet Q) p q a.toFun
    ∂(shellSkewCoeffLaw P ν hκ)) = _
  rw [cubeSet_eq_translateSet_originCube_of_triadicCube Q]
  exact shell_expectedResponse_translated_cube hP hκ ν hν _ _ p q

end SpontaneousStochasticity.Grad
