module

public import SpontaneousStochasticity.Statements.Defs.BoundedLipschitzDist
public import SpontaneousStochasticity.Statements.Defs.GaussianLaw
import SpontaneousStochasticity.Smallball.Estimate

/-! # Closed-ball bounds from the Gaussian comparison -/

public section

namespace SpontaneousStochasticity.Gauss

open Homogenization MeasureTheory

/-- The same dimension-only constant works for every bounded-Lipschitz error
rate. In particular it applies at the rates `1/90` and `1/96`. -/
theorem gaussian_closedBall_bound (d : ℕ) :
    ∃ Cd : ℝ, 0 < Cd ∧ ∀ {gamma C a : ℝ}, 0 < gamma → 0 < C →
      ∀ (mu : ProbabilityMeasure (Vec d)),
        boundedLipschitzDist mu (gaussianLaw (0 : Vec d) (Matrix.diagonal (fun _ => 2))
          (Matrix.PosSemidef.diagonal (fun _ => by norm_num))) ≤ C * gamma ^ a →
        ∀ (r : ℝ), 0 < r → ∀ y : Vec d,
          (mu.toMeasure {z | euclideanDist z y ≤ r}).toReal ≤
            Cd * r ^ d + Cd * C ^ ((d : ℝ) / (d + 1)) * gamma ^ (a * ((d : ℝ) / (d + 1))) := by
  obtain ⟨Cd, hCd, hball⟩ := Smallball.smallball_gaussianLaw_two d
  refine ⟨Cd, hCd, ?_⟩
  intro gamma C a hg hC mu hbl r hr y
  let eta := gaussianLaw (0 : Vec d) (Matrix.diagonal (fun _ => 2))
    (Matrix.PosSemidef.diagonal (fun _ => by norm_num))
  let p := (d : ℝ) / (d + 1)
  have hp : 0 ≤ p := by positivity
  have hb : 0 ≤ boundedLipschitzDist mu eta := by
    unfold boundedLipschitzDist
    apply Real.sSup_nonneg
    rintro _ ⟨g, K, _, _, _, rfl⟩
    exact abs_nonneg _
  have hpow : (boundedLipschitzDist mu eta) ^ p ≤ C ^ p * gamma ^ (a * p) := by
    calc
      _ ≤ (C * gamma ^ a) ^ p := Real.rpow_le_rpow hb hbl hp
      _ = _ := by rw [Real.mul_rpow hC.le (Real.rpow_nonneg hg.le _), ← Real.rpow_mul hg.le]
  have hball' := hball mu y r hr
  have hnonneg : 0 ≤ Cd * (r ^ d + (boundedLipschitzDist mu eta) ^ p) := by
    exact mul_nonneg hCd.le (add_nonneg (pow_nonneg hr.le _) (Real.rpow_nonneg hb _))
  calc
    _ ≤ Cd * (r ^ d + (boundedLipschitzDist mu eta) ^ p) := by
      exact (ENNReal.toReal_le_of_le_ofReal hnonneg hball')
    _ ≤ Cd * (r ^ d + C ^ p * gamma ^ (a * p)) :=
      mul_le_mul_of_nonneg_left (add_le_add_right hpow _) hCd.le
    _ = _ := by ring

end SpontaneousStochasticity.Gauss
