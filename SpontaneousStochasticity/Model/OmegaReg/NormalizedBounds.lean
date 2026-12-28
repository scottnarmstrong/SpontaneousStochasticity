module

public import SpontaneousStochasticity.Model.OmegaReg.BallBounds
public import SpontaneousStochasticity.Model.OmegaReg.Scaling

/-! # Pointwise tests in unit-scale coordinates -/

public section

namespace SpontaneousStochasticity.Model
open Algsuperdiff.Frozen.Assumptions Homogenization Homogenization.Book.Ch02
open scoped Matrix.Norms.Elementwise

variable {d : ℕ}

/-- The largest of the three ambient norms of a shell at a point. -/
@[expose] noncomputable def omegaRegShellSize (j : ShellField d) (x : Vec d) : ℝ :=
  max ‖j x‖ (max ‖j.deriv x‖ ‖j.secondDeriv x‖)

private theorem omegaReg_scaled_pointwise_iff (gamma : ℝ) (k : ℕ) (n : ℤ)
    (q : ShellField d) (x : Vec d) (C : ℝ) :
    ‖ShellField.triadicScale gamma n q x‖ ≤ C * omegaRegWeight gamma k n 0 ∧
      ‖(ShellField.triadicScale gamma n q).deriv x‖ ≤ C * omegaRegWeight gamma k n 1 ∧
      ‖(ShellField.triadicScale gamma n q).secondDeriv x‖ ≤ C * omegaRegWeight gamma k n 2 ↔
    omegaRegShellSize q (((3 : ℝ) ^ n)⁻¹ • x) ≤ C * Real.sqrt (1 + (k : ℝ) + n.natAbs) := by
  simp only [omegaRegShellSize, max_le_iff, omegaRegWeight, Nat.cast_zero, Nat.cast_one,
    Nat.cast_ofNat, sub_zero, omegaReg_norm_triadicScale, omegaReg_norm_deriv_triadicScale,
    omegaReg_norm_secondDeriv_triadicScale]
  have cancel (t a b c : ℝ) (ht : 0 < t) : t * a ≤ b * (c * t) ↔ a ≤ b * c := by
    rw [← mul_assoc, mul_comm (b * c), mul_le_mul_iff_right₀ ht]
  rw [cancel _ _ _ _ (by positivity), cancel _ _ _ _ (by positivity),
    cancel _ _ _ _ (by positivity)]

/-- Membership is equivalent to a single uniform bound over shells rescaled to
unit length and unit amplitude. The point is tested in the original dyadic ball. -/
theorem omegaReg_iff_normalized_bounds {gamma : ℝ} {j : ShellSequence d} :
    j ∈ OmegaReg d gamma ↔ ∃ C : ℝ, 0 ≤ C ∧
      ∀ (k : ℕ) (n : ℤ) (x : Vec d), vecNorm ((3 : ℝ) ^ n • x) < (2 : ℝ) ^ k →
        omegaRegShellSize (ShellField.triadicScale gamma (-n) (j n)) x ≤
          C * Real.sqrt (1 + (k : ℝ) + n.natAbs) := by
  rw [omegaReg_iff_bounds]
  have hunscale (n : ℤ) :
      ShellField.triadicScale gamma n (ShellField.triadicScale gamma (-n) (j n)) = j n := by
    rw [omegaReg_triadicScale_add, add_neg_cancel, omegaReg_triadicScale_zero]
  have hleft (n : ℤ) (x : Vec d) :
      ((3 : ℝ) ^ n)⁻¹ • ((3 : ℝ) ^ n • x) = x := by
    rw [smul_smul, inv_mul_cancel₀ (by positivity), one_smul]
  have hright (n : ℤ) (x : Vec d) :
      (3 : ℝ) ^ n • (((3 : ℝ) ^ n)⁻¹ • x) = x := by
    rw [smul_smul, mul_inv_cancel₀ (by positivity), one_smul]
  constructor
  · rintro ⟨C, hC, h⟩
    refine ⟨C, hC, fun k n x hx => ?_⟩
    have H := omegaReg_scaled_pointwise_iff gamma k n
      (ShellField.triadicScale gamma (-n) (j n)) ((3 : ℝ) ^ n • x) C
    rw [hunscale, hleft] at H
    exact H.1 (h k n _ hx)
  · rintro ⟨C, hC, h⟩
    refine ⟨C, hC, fun k n x hx => ?_⟩
    have H := omegaReg_scaled_pointwise_iff gamma k n
      (ShellField.triadicScale gamma (-n) (j n)) x C
    rw [hunscale] at H
    exact H.2 (h k n _ (by rwa [hright]))

end SpontaneousStochasticity.Model
