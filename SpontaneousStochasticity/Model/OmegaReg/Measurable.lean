module

public import SpontaneousStochasticity.Model.OmegaReg.NormalizedBounds

/-! # Measurability of the shell regularity event -/

public section

namespace SpontaneousStochasticity.Model
open Algsuperdiff.Frozen.Assumptions Homogenization Homogenization.Book.Ch02
open scoped Matrix.Norms.Elementwise

variable {d : ℕ}

private theorem omegaRegShellSize_continuous (x : Vec d) :
    Continuous (fun j : ShellField d => omegaRegShellSize j x) :=
  (ShellField.continuous_eval x).norm.max
    ((ShellField.continuous_eval_deriv x).norm.max (ShellField.continuous_eval_secondDeriv x).norm)

/-- In the compact-open shell carrier, for each fixed bound all pointwise tests
are closed. A countable union over integral bounds then gives measurability. -/
theorem omegaReg_measurableSet (gamma : ℝ) : MeasurableSet (OmegaReg d gamma) := by
  let S (a : ℕ) : Set (ShellSequence d) := ⋂ k : ℕ, ⋂ n : ℤ,
    ⋂ x : {x : Vec d | vecNorm ((3 : ℝ) ^ n • x) < (2 : ℝ) ^ k},
      {j | omegaRegShellSize (ShellField.triadicScale gamma (-n) (j n)) x.1 ≤
        (a : ℝ) * Real.sqrt (1 + (k : ℝ) + n.natAbs)}
  have he : OmegaReg d gamma = ⋃ a, S a := by
    ext j
    rw [omegaReg_iff_normalized_bounds]
    simp only [S, Set.mem_iUnion, Set.mem_iInter, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨C, _, h⟩
      obtain ⟨a, ha⟩ := exists_nat_ge C
      exact ⟨a, fun k n x => (h k n x.1 x.2).trans
        (mul_le_mul_of_nonneg_right ha (Real.sqrt_nonneg _))⟩
    · rintro ⟨a, h⟩
      exact ⟨a, Nat.cast_nonneg _, fun k n x hx => h k n ⟨x, hx⟩⟩
  rw [he]
  refine MeasurableSet.iUnion fun a => MeasurableSet.iInter fun k =>
    MeasurableSet.iInter fun n => ?_
  let T : Set (ShellField d) :=
    ⋂ x : {x : Vec d | vecNorm ((3 : ℝ) ^ n • x) < (2 : ℝ) ^ k},
      {q | omegaRegShellSize (ShellField.triadicScale gamma (-n) q) x.1 ≤
        (a : ℝ) * Real.sqrt (1 + (k : ℝ) + n.natAbs)}
  have hT : IsClosed T := by
    refine isClosed_iInter fun x => ?_
    exact isClosed_le ((omegaRegShellSize_continuous x.1).comp
      (ShellField.continuous_triadicScale gamma (-n))) continuous_const
  have heq : (⋂ x : {x : Vec d | vecNorm ((3 : ℝ) ^ n • x) < (2 : ℝ) ^ k},
      {j : ShellSequence d | omegaRegShellSize (ShellField.triadicScale gamma (-n) (j n)) x.1 ≤
        (a : ℝ) * Real.sqrt (1 + (k : ℝ) + n.natAbs)}) =
      (fun j : ShellSequence d => j n) ⁻¹' T := by
    ext j
    simp only [T, Set.mem_iInter, Set.mem_preimage, Set.mem_ofPred_eq]
  rw [heq]
  exact hT.measurableSet.preimage (ShellField.measurable_shellCoordinate n)

end SpontaneousStochasticity.Model
