module

public import Algsuperdiff.Section4.Support.Dirichlet
public import Homogenization.Book.Ch02.Theorems.MatrixOperatorNorm
import Algsuperdiff.Section5.Support.VecGauge
import Algsuperdiff.Assumptions.ShellField.J2Observable

/-! # The half-Hölder seminorm of the divergence load

Convert the Euclidean vector and spatial norms used in the paper to the
ambient product norms used by the ABK comparison.
-/

public section

namespace SpontaneousStochasticity.ABKHomogenization

open Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section4.Support Algsuperdiff.Section5.Support

/-- A Euclidean half-Hölder bound implies an ABK bound with a dimension-only
factor. The numerator only uses the inequality from the product norm to the
Euclidean norm. -/
theorem abk_halfHolderBound_of_euclidean {d : ℕ} {U : Set (Vec d)}
    {g : Vec d → Vec d} {K : ℝ} (hK : 0 ≤ K)
    (hg : ∀ x ∈ U, ∀ y ∈ U, vecNorm (g x - g y) ≤ K * Real.sqrt (vecNorm (x - y))) :
    HolderSeminormBoundOn U (1 / 2) (Real.sqrt (Real.sqrt d) * K) g := by
  intro x hx y hy
  calc
    ‖g x - g y‖ ≤ vecNorm (g x - g y) := ShellField.norm_vec_le_vecNorm _
    _ ≤ K * Real.sqrt (vecNorm (x - y)) := hg x hx y hy
    _ ≤ K * Real.sqrt (Real.sqrt d * ‖x - y‖) :=
      mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (vecNorm_le_sqrt_dim_mul_norm _)) hK
    _ = (Real.sqrt (Real.sqrt d) * K) * ‖x - y‖ ^ (1 / 2 : ℝ) := by
      rw [Real.sqrt_mul (Real.sqrt_nonneg _), ← Real.sqrt_eq_rpow, mul_left_comm, mul_assoc]

end SpontaneousStochasticity.ABKHomogenization
