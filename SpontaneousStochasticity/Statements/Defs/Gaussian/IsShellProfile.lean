module

public import Homogenization.Geometry.SignedPermutation
public import Homogenization.Book.Ch02.Theorems.MatrixOperatorNorm
public import Mathlib.Analysis.Calculus.ContDiff.Defs
import Algsuperdiff.Frozen.Assumptions.ShellField
import Mathlib.Probability.Notation

/-! # Gaussian shell example -/

public section
set_option autoImplicit false
namespace SpontaneousStochasticity.Gaussian
open Algsuperdiff.Frozen.Assumptions Homogenization MeasureTheory ProbabilityTheory
open scoped ContDiff

/-- The profile class of the Gaussian example: a nonzero smooth function supported in the
(open, Euclidean) ball of radius `√d / 2` and invariant under permutations and reflections of the
coordinates (equivalently, under every signed permutation matrix). -/
structure IsShellProfile (d : ℕ) (psi : Vec d → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ psi
  ne_zero : psi ≠ 0
  tsupport_subset : tsupport psi ⊆ {x | Book.Ch02.vecNorm x < Real.sqrt d / 2}
  signedPerm_invariant :
    ∀ R : Mat d, IsSignedPermutationMatrix R → ∀ x, psi (matVecMul R x) = psi x

end SpontaneousStochasticity.Gaussian
