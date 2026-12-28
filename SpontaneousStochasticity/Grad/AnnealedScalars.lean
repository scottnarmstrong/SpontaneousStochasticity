module

public import SpontaneousStochasticity.Grad.SkewCoefficientLaw
public import Homogenization.Book.Ch04.AnnealedDefinitions
import SpontaneousStochasticity.Grad.SkewCoefficientSymmetry
import Homogenization.Book.Ch04.Theorems.Scalarization
import Mathlib.LinearAlgebra.Matrix.Trace

/-! # The scalar annealed coarse blocks

The expectations use the pushforward of the actual coefficient on the
shell space. Normalize the traces by the dimension, and use signed
permutations and adjoint invariance to identify the scalar matrices.
-/

public section

namespace SpontaneousStochasticity.Grad

open Homogenization Homogenization.Book Homogenization.Book.Ch04 MeasureTheory

variable {d : ℕ} {gamma cstar : ℝ} {P : ProbabilityMeasure (ShellSequence d)}

/-- Normalized trace of the annealed upper-left block. -/
@[expose] noncomputable def shellAnnealedB (μ : RestrictionCoeffLaw d) (n : ℤ) : ℝ :=
  (annealedBAtScale μ n).trace / d

/-- Normalized trace of the annealed inverse-star block. -/
@[expose] noncomputable def shellAnnealedInverseStar (μ : RestrictionCoeffLaw d) (n : ℤ) : ℝ :=
  (annealedSigmaStarInvAtScale μ n).trace / d

private theorem eq_trace_smul_one_of_isScalarMatrix [NeZero d] {M : Mat d}
    (h : IsScalarMatrix M) : M = (M.trace / (d : ℝ)) • (1 : Mat d) := by
  obtain ⟨a, ha⟩ := h
  have hd : (d : ℝ) ≠ 0 := by exact_mod_cast (NeZero.ne d)
  have he : M.trace / (d : ℝ) = a := by
    rw [ha, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, smul_eq_mul, mul_div_cancel_right₀ _ hd]
  rw [he]
  exact ha

/-- Lemma 4.2: the means of the diagonal blocks are multiples of the identity, and the mean of the
mixed block vanishes. -/
theorem shell_annealed_scalar_blocks (hP : ShellLaw d gamma cstar P)
    {κ : ShellSequence d → Vec d → Mat d} {ρ : ℝ} (hκ : Blocks.IsStationarySkewField P κ ρ)
    (ν : ℝ) (hν : 0 < ν) (n : ℤ) :
    let μ := shellSkewCoeffLaw P ν hκ
    annealedBAtScale μ n = shellAnnealedB μ n • (1 : Mat d) ∧
      annealedSigmaStarInvAtScale μ n = shellAnnealedInverseStar μ n • (1 : Mat d) ∧
      annealedSigmaStarInvKappaMeanAtScale μ n = 0 := by
  have hd : 2 ≤ d := by
    obtain ⟨h, _, _, _, _, _⟩ := hP
    exact h.dimension
  let : NeZero d := ⟨by omega⟩
  let μ := shellSkewCoeffLaw P ν hκ
  have h := Internal.annealedPrimitiveScalarizationData_of_isotropic_adjoint
    (shellSkewCoeffLaw_carrier ν hν hκ) (shellSkewCoeffLaw_isotropic ν hκ)
    (shellSkewCoeffLaw_adjoint ν hκ) n
  exact ⟨eq_trace_smul_one_of_isScalarMatrix
    (Internal.annealedBAtScale_isScalarMatrix_of_invariant μ n h.bFlip h.bSwap),
    eq_trace_smul_one_of_isScalarMatrix
      (Internal.annealedSigmaStarInvAtScale_isScalarMatrix_of_invariant μ n h.sigmaStarInvFlip h.sigmaStarInvSwap),
    h.sigmaStarInvKappaMean_eq_zero⟩

end SpontaneousStochasticity.Grad
