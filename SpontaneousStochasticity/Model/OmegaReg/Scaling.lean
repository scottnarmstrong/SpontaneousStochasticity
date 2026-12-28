module

public import SpontaneousStochasticity.Statements.Defs.ShellSequence
public import Algsuperdiff.Assumptions.ShellField.Actions
public import Algsuperdiff.Assumptions.ShellField.J2Observable

/-! # Triadic scaling of the shell values and derivatives -/

public section

namespace SpontaneousStochasticity.Model
open Algsuperdiff.Frozen.Assumptions Homogenization
open scoped Matrix.Norms.Elementwise

variable {d : ℕ}

theorem omegaReg_triadicScale_zero (gamma : ℝ) (j : ShellField d) :
    ShellField.triadicScale gamma 0 j = j := by
  apply ShellField.ext
  intro x
  rw [ShellField.triadicScale_apply, Int.cast_zero, mul_zero, zpow_zero, inv_one, one_smul]
  change ((3 : ℝ) ^ (0 : ℝ)) • j x = j x
  rw [Real.rpow_zero, one_smul]

theorem omegaReg_triadicScale_add (gamma : ℝ) (a b : ℤ) (j : ShellField d) :
    ShellField.triadicScale gamma a (ShellField.triadicScale gamma b j) =
      ShellField.triadicScale gamma (a + b) j := by
  apply ShellField.ext
  intro x
  rw [ShellField.triadicScale_apply, ShellField.triadicScale_apply,
    ShellField.triadicScale_apply, smul_smul, smul_smul, Int.cast_add, mul_add]
  change ((3 : ℝ) ^ (gamma * (a : ℝ)) * (3 : ℝ) ^ (gamma * (b : ℝ))) •
    j ((((3 : ℝ) ^ b)⁻¹ * ((3 : ℝ) ^ a)⁻¹) • x) =
      (3 : ℝ) ^ (gamma * (a : ℝ) + gamma * (b : ℝ)) • j ((((3 : ℝ) ^ (a + b))⁻¹) • x)
  rw [Real.rpow_add (by norm_num : (0 : ℝ) < 3), zpow_add₀ (by norm_num : (3 : ℝ) ≠ 0),
    mul_inv_rev]

private theorem omegaReg_triadic_factor (gamma : ℝ) (n : ℤ) (i : ℕ) :
    (3 : ℝ) ^ (gamma * (n : ℝ)) * (((3 : ℝ) ^ n)⁻¹) ^ i =
      (3 : ℝ) ^ ((gamma - (i : ℝ)) * (n : ℝ)) := by
  rw [← Real.rpow_intCast, ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 3),
    ← Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 3),
    ← Real.rpow_add (by norm_num : (0 : ℝ) < 3)]
  congr 1
  ring

theorem omegaReg_norm_triadicScale (gamma : ℝ) (n : ℤ) (j : ShellField d) (x : Vec d) :
    ‖ShellField.triadicScale gamma n j x‖ =
      (3 : ℝ) ^ (gamma * (n : ℝ)) * ‖j (((3 : ℝ) ^ n)⁻¹ • x)‖ := by
  rw [ShellField.triadicScale_apply]
  change ‖((3 : ℝ) ^ (gamma * (n : ℝ))) • _‖ = _
  rw [norm_smul, Real.norm_of_nonneg (by positivity)]

theorem omegaReg_norm_deriv_triadicScale (gamma : ℝ) (n : ℤ) (j : ShellField d) (x : Vec d) :
    ‖(ShellField.triadicScale gamma n j).deriv x‖ =
      (3 : ℝ) ^ ((gamma - 1) * (n : ℝ)) * ‖j.deriv (((3 : ℝ) ^ n)⁻¹ • x)‖ := by
  rw [ShellField.triadicScale, ShellField.rescale, ShellField.scale_deriv,
    ShellField.spatialScale_deriv]
  change ‖((3 : ℝ) ^ (gamma * (n : ℝ))) • (((3 : ℝ) ^ n)⁻¹ • _)‖ = _
  rw [norm_smul, norm_smul, Real.norm_of_nonneg (by positivity),
    Real.norm_of_nonneg (by positivity), ← mul_assoc]
  simpa only [pow_one, Nat.cast_one] using
    congrArg (· * ‖j.deriv (((3 : ℝ) ^ n)⁻¹ • x)‖) (omegaReg_triadic_factor gamma n 1)

theorem omegaReg_norm_secondDeriv_triadicScale (gamma : ℝ) (n : ℤ)
    (j : ShellField d) (x : Vec d) :
    ‖(ShellField.triadicScale gamma n j).secondDeriv x‖ =
      (3 : ℝ) ^ ((gamma - 2) * (n : ℝ)) * ‖j.secondDeriv (((3 : ℝ) ^ n)⁻¹ • x)‖ := by
  let _ : NormedSpace ℝ (ShellField.MatrixSecondDerivative d) :=
    ShellField.instNormedSpaceHessianCarrier d
  rw [ShellField.triadicScale, ShellField.rescale, ShellField.scale_secondDeriv,
    ShellField.spatialScale_secondDeriv]
  change ‖((3 : ℝ) ^ (gamma * (n : ℝ))) • ((((3 : ℝ) ^ n)⁻¹) ^ 2 • _)‖ = _
  rw [norm_smul, norm_smul, Real.norm_of_nonneg (by positivity),
    Real.norm_of_nonneg (by positivity), ← mul_assoc]
  simpa only [Nat.cast_ofNat] using
    congrArg (· * ‖j.secondDeriv (((3 : ℝ) ^ n)⁻¹ • x)‖) (omegaReg_triadic_factor gamma n 2)

end SpontaneousStochasticity.Model
