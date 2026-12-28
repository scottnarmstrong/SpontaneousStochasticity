module

public import SpontaneousStochasticity.Interfaces.Contract
import SpontaneousStochasticity.Diffstat.Viscosity
import Mathlib.Tactic.Linarith

/-! # The uniform bound for the stationary sensitivity -/

public section

namespace SpontaneousStochasticity.Iterate

open Homogenization MeasureTheory Set Diffstat Grad
open scoped InnerProductSpace

private theorem rate_fullGradient_norm_sq {d : ℕ} {P : ProbabilityMeasure (ShellSequence d)}
    (e : Vec d) (F : ShellGradientL2 P) :
    ‖stationaryFullGradient P e F‖ ^ 2 =
      ∫ w, ‖HilbertVec.ofVec e + F w‖ ^ 2 ∂P.toMeasure := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [ae_stationaryFullGradient_apply e F] with w hw
  rw [hw, real_inner_self_eq_norm_sq]

/-- At every cutoff and positive viscosity, Cauchy–Schwarz bounds the
normalized viscosity derivative by one. -/
theorem cutoffSensitivity_le_one {d : ℕ} [NeZero d] {gamma cstar : ℝ}
    {P : ProbabilityMeasure (ShellSequence d)} (hP : ShellLaw d gamma cstar P)
    (m : ℤ) (nu : Set.Ioi (0 : ℝ)) :
    Interfaces.Contract.cutoffSensitivity P hP m nu ≤ 1 := by
  let i : Fin d := ⟨0, Nat.pos_of_ne_zero (NeZero.ne d)⟩
  let e := basisVec i
  obtain ⟨hd, hF, hH⟩ := effectiveDiffusivity_hasDerivAt_energy hP m nu e (vecNormSq_basisVec i)
  let hκ := Blocks.retainedShellSum_cutoff_isStationarySkewField hP m
  let F := stationaryCorrection hP hκ nu e
  let H := stationaryCorrection hP (stationarySkewField_neg hκ) nu e
  let G := stationaryFullGradient P e F
  let J := stationaryFullGradient P e H
  let s := (effectiveDiffusivity P hP m nu : ℝ)
  have heq : ⟪G, J⟫_ℝ = ∫ w, ⟪HilbertVec.ofVec e + F w, HilbertVec.ofVec e + H w⟫_ℝ ∂P.toMeasure := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [ae_stationaryFullGradient_apply e F, ae_stationaryFullGradient_apply e H]
      with w hw₁ hw₂
    exact congrArg₂ (inner ℝ) hw₁ hw₂
  have hG : nu.1 * ‖G‖ ^ 2 = s := by
    change nu.1 * ‖stationaryFullGradient P e F‖ ^ 2 = s
    rw [rate_fullGradient_norm_sq]
    exact hF
  have hJ : nu.1 * ‖J‖ ^ 2 = s := by
    change nu.1 * ‖stationaryFullGradient P e H‖ ^ 2 = s
    rw [rate_fullGradient_norm_sq]
    exact hH
  have hd' := hd.hasDerivWithinAt.derivWithin (uniqueDiffOn_Ioi (0 : ℝ) nu.1 nu.2)
  change nu.1 * |derivWithin _ (Ioi 0) nu.1| / s ≤ 1
  rw [hd', ← heq, div_le_iff₀ (effectiveDiffusivity P hP m nu).2, one_mul]
  calc
    _ ≤ nu.1 * (‖G‖ * ‖J‖) :=
      mul_le_mul_of_nonneg_left (abs_real_inner_le_norm G J) nu.2.le
    _ ≤ s := by
      have hh := mul_nonneg nu.2.le (sq_nonneg (‖G‖ - ‖J‖))
      nlinarith only [hh, hG, hJ]

end SpontaneousStochasticity.Iterate
