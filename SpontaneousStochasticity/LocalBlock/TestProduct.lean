module

public import SpontaneousStochasticity.PairingScaling.Normalize
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Homogenization.Probability.Source.Coarse

/-! # Multiplication and scale restriction of cutoff pairing tests -/

public section

namespace SpontaneousStochasticity.LocalBlock

open Homogenization PairingScaling Pairing
open scoped ENNReal

/-- The scaled test size is submultiplicative. The product rule controls
the derivative term, with the same scaling on both factors. -/
theorem localBlock_pairingTestSize_mul {d : ℕ} (m : ℤ)
    (u v : Vec d → ℝ) (hu : ContDiff ℝ 1 u) (hv : ContDiff ℝ 1 v) :
    pairingTestSize m (u * v) ≤ pairingTestSize m u * pairingTestSize m v := by
  let L := ENNReal.ofReal ((3 : ℝ) ^ m)
  let A (f : Vec d → ℝ) := ⨆ x, ENNReal.ofReal |f x|
  let D (f : Vec d → ℝ) (x : Vec d) : Vec d := fun i => fderiv ℝ f x (basisVec i)
  let G (f : Vec d → ℝ) := ⨆ x, ENNReal.ofReal (euclideanNorm (D f x))
  have hA : A (u * v) ≤ A u * A v := by
    refine iSup_le fun x => ?_
    change ENNReal.ofReal |u x * v x| ≤ _
    rw [abs_mul, ENNReal.ofReal_mul (abs_nonneg _)]
    exact mul_le_mul' (le_iSup (fun x => ENNReal.ofReal |u x|) x)
      (le_iSup (fun x => ENNReal.ofReal |v x|) x)
  have hG : G (u * v) ≤ A u * G v + A v * G u := by
    refine iSup_le fun x => ?_
    have he : D (u * v) x = u x • D v x + v x • D u x := by
      funext i
      unfold D
      rw [fderiv_mul (hu.differentiable (by norm_num)).differentiableAt
        (hv.differentiable (by norm_num)).differentiableAt]
      rfl
    change ENNReal.ofReal (euclideanNorm (D (u * v) x)) ≤ _
    rw [he]
    refine (ENNReal.ofReal_le_ofReal (Homogenization.Source.Coarse.euclideanNorm_add_le _ _)).trans ?_
    rw [ENNReal.ofReal_add (euclideanNorm_nonneg _) (euclideanNorm_nonneg _),
      euclideanNorm_smul, euclideanNorm_smul, ENNReal.ofReal_mul (abs_nonneg _),
      ENNReal.ofReal_mul (abs_nonneg _)]
    exact add_le_add
      (mul_le_mul' (le_iSup (fun x => ENNReal.ofReal |u x|) x)
        (le_iSup (fun x => ENNReal.ofReal (euclideanNorm (D v x))) x))
      (mul_le_mul' (le_iSup (fun x => ENNReal.ofReal |v x|) x)
        (le_iSup (fun x => ENNReal.ofReal (euclideanNorm (D u x))) x))
  change A (u * v) + L * G (u * v) ≤ (A u + L * G u) * (A v + L * G v)
  calc
    _ ≤ A u * A v + L * (A u * G v + A v * G u) :=
      add_le_add hA (mul_le_mul_right hG _)
    _ ≤ A u * A v + L * (A u * G v + A v * G u) + (L * G u) * (L * G v) :=
      le_add_right le_rfl
    _ = _ := by simp only [mul_add, add_mul]; ac_rfl

/-- A top-scale admissible test has size at most one at every smaller
scale. This is the scale comparison needed when inserting a fine bump. -/
theorem localBlock_pairingTestSize_le_one {d : ℕ} {m r : ℤ}
    (hm : m ≤ r) {U : Set (Vec d)} {φ : Vec d → ℝ}
    (hφ : IsLocalPairingTest r U φ) : pairingTestSize m φ ≤ 1 := by
  unfold pairingTestSize
  refine (add_le_add_right (mul_le_mul_left ?_ _) _).trans hφ.2.2.2
  exact ENNReal.ofReal_le_ofReal (zpow_le_zpow_right₀ (by norm_num) hm)

/-- Translating the test does not change its scaled size. -/
theorem localBlock_pairingTestSize_translate {d : ℕ} (m : ℤ)
    (χ : Vec d → ℝ) (hχ : ContDiff ℝ 1 χ) (z : Vec d) :
    pairingTestSize m (fun x => χ (x - z)) = pairingTestSize m χ := by
  let φ := fun x : Vec d => x - z
  have hφ : Function.Surjective φ := fun x => ⟨x + z, add_sub_cancel_right x z⟩
  have hd (x : Vec d) : fderiv ℝ (fun x => χ (x - z)) x = fderiv ℝ χ (x - z) := by
    have hh := ((hasFDerivAt_id (𝕜 := ℝ) x).sub_const z)
    exact (((hχ.differentiable (by norm_num) (x - z)).hasFDerivAt.comp x hh).fderiv).trans
      (ContinuousLinearMap.comp_id _)
  unfold pairingTestSize
  simp_rw [hd]
  rw [hφ.iSup_comp (fun x => ENNReal.ofReal |χ x|),
    hφ.iSup_comp (fun x => ENNReal.ofReal (euclideanNorm (fun i => fderiv ℝ χ x (basisVec i))))]

end SpontaneousStochasticity.LocalBlock
