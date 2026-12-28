module

public import SpontaneousStochasticity.Cellpair.CellInequality
import SpontaneousStochasticity.Cellpair.Cost

/-! # Gradient means tested in the pure-current direction -/

public section

namespace SpontaneousStochasticity.Cellpair

open Homogenization Homogenization.Book.Ch02 MeasureTheory TopologicalSpace

/-- The pure-current test bounds the Euclidean mean gradient on one cell
in terms of unnormalized energy and divergence on that cell. -/
theorem sqrt_volume_mul_norm_cellpair_gradient_mean_le {d : ℕ} [NeZero d] {gamma : ℝ}
    (hgamma : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32) (k : OmegaReg d gamma)
    (Q : Homogenization.TriadicCube d) (ν : {v : ℝ // 0 < v}) (reverse : Bool)
    {K a : ℝ} (hK : 1 ≤ K) (ha : 0 < a) (ha' : a ≤ 1 / 2)
    (hcost : ∀ n : ℕ, ∀ R ∈ descendantsAtDepth Q n,
      matrixNorm (Book.Ch02.sigmaStarInvCoarse (cubeDomain R)
        (anchoredCellCoeff hgamma k (cubeDomain R) ν reverse)) ≤
        K * cubeScaleFactor R ^ (-a))
    (v : H1Function (openCubeSet Q))
    (j : CurrentWithDivergence (⟨openCubeSet Q, isOpen_openCubeSet Q⟩ : Opens (Vec d))) :
    let U := cubeDomain Q
    let A := anchoredCellCoeff hgamma k U ν reverse
    let Z : DoubledField d := ⟨v.grad, fun x i => j.1.1 x i⟩
    Real.sqrt (cubeVolume Q) * ‖HilbertVec.ofVec (averageVec U v.grad)‖ ≤
      Real.sqrt K * cubeScaleFactor Q ^ (-a / 2) *
        Real.sqrt (∫ x in openCubeSet Q, doubledBlockPairingIntegrand U A Z Z x) +
      (Real.sqrt (d : ℝ) * K * cubeScaleFactor Q ^ (1 - a)) *
        Real.sqrt (∫ x in openCubeSet Q, (j.1.2 x) ^ 2) := by
  let U := cubeDomain Q
  let A := anchoredCellCoeff hgamma k U ν reverse
  let z := HilbertVec.ofVec (averageVec U v.grad)
  let r := cubeScaleFactor Q
  let Z : DoubledField d := ⟨v.grad, fun x i => j.1.1 x i⟩
  let E := ∫ x in openCubeSet Q, doubledBlockPairingIntegrand U A Z Z x
  let D := ∫ x in openCubeSet Q, (j.1.2 x) ^ 2
  have hK0 : 0 ≤ K := zero_le_one.trans hK
  have hr : 0 < r := by dsimp [r, cubeScaleFactor]; positivity
  change Real.sqrt (cubeVolume Q) * ‖z‖ ≤
    Real.sqrt K * r ^ (-a / 2) * Real.sqrt E +
      Real.sqrt (d : ℝ) * K * r ^ (1 - a) * Real.sqrt D
  by_cases hz : z = 0
  · rw [hz, norm_zero, mul_zero]
    positivity
  have hn : 0 < ‖z‖ := norm_pos_iff.mpr hz
  let b := ‖z‖⁻¹ • z
  have hb : ‖b‖ = 1 := by
    rw [show ‖b‖ = ‖‖z‖⁻¹‖ * ‖z‖ from norm_smul _ _, Real.norm_eq_abs,
      abs_of_nonneg (inv_nonneg.mpr hn.le), inv_mul_cancel₀ hn.ne']
  let P : BlockVec d := (0, b.toVec)
  have h := abs_cellpair_mean_pairing_le hgamma k Q ν reverse hK ha ha'
    (fun n _ R hR => hcost n R hR) v j P
  change |vecDot z.toVec (‖z‖⁻¹ • z.toVec) + vecDot (averageVec U Z.flux) 0| ≤ _ at h
  rw [vecDot_zero_right, add_zero, vecDot_smul_right, ← HilbertVec.norm_sq_eq_vecDot, pow_two,
    ← mul_assoc, inv_mul_cancel₀ hn.ne', one_mul, abs_of_nonneg hn.le] at h
  have hcost0 := ((isGreatest_cellpair_pure_current U A).2 ⟨b, hb, rfl⟩).trans
    (hcost 0 Q (by simp))
  have hs : Real.sqrt (K * r ^ (-a)) = Real.sqrt K * r ^ (-a / 2) := by
    rw [Real.sqrt_mul hK0, Real.sqrt_eq_rpow (r ^ (-a)), ← Real.rpow_mul hr.le]
    congr 1
    ring
  have h' := h.trans (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hcost0)
    (by positivity [hr.le]))
  change ‖z‖ ≤ Real.sqrt (K * r ^ (-a)) *
    (Real.sqrt ((volume (openCubeSet Q)).toReal⁻¹ * E) +
      Real.sqrt (d : ℝ) * Real.sqrt K * r ^ (1 - a / 2) *
        Real.sqrt ((volume (openCubeSet Q)).toReal⁻¹ * D)) at h'
  rw [volume_openCubeSet_toReal, hs, Real.sqrt_mul (inv_nonneg.mpr (cubeVolume_pos Q).le),
    Real.sqrt_mul (inv_nonneg.mpr (cubeVolume_pos Q).le), Real.sqrt_inv] at h'
  refine (mul_le_mul_of_nonneg_left h' (Real.sqrt_nonneg _)).trans_eq ?_
  have hV : 0 < Real.sqrt (cubeVolume Q) := Real.sqrt_pos.mpr (cubeVolume_pos Q)
  have hpow : r ^ (-a / 2) * r ^ (1 - a / 2) = r ^ (1 - a) := by
    rw [← Real.rpow_add hr]
    congr 1
    ring
  calc
    _ = Real.sqrt K * r ^ (-a / 2) * Real.sqrt E +
        Real.sqrt (d : ℝ) * (Real.sqrt K) ^ 2 *
          (r ^ (-a / 2) * r ^ (1 - a / 2)) * Real.sqrt D := by
      field_simp [hV.ne']
    _ = _ := by rw [Real.sq_sqrt hK0, hpow]

end SpontaneousStochasticity.Cellpair
