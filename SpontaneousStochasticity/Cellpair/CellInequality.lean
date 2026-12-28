module

public import SpontaneousStochasticity.Cellpair.Minimizer
public import SpontaneousStochasticity.Cellpair.CurrentPairing
import SpontaneousStochasticity.Cellpair.CorrectorEstimate
import SpontaneousStochasticity.Cellpair.IntegratedEnergy
import Homogenization.Sobolev.Foundations.CubeNeumannW22CZ.WeakInteriorDQ.SmoothLimit

/-! # Cell pairing for arbitrary Sobolev trace -/

public section

namespace SpontaneousStochasticity.Cellpair

open Homogenization Homogenization.Book.Ch02 MeasureTheory TopologicalSpace
open scoped ENNReal

/-- Pair the two means against the swapped slope. The cost hypothesis uses
only strict descendants and is uniform in the chosen stream sign. -/
theorem abs_cellpair_mean_pairing_le {d : ℕ} [NeZero d] {gamma : ℝ}
    (hgamma : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32) (k : OmegaReg d gamma)
    (Q : Homogenization.TriadicCube d) (ν : {v : ℝ // 0 < v}) (reverse : Bool)
    {K a : ℝ} (hK : 1 ≤ K) (ha : 0 < a) (ha' : a ≤ 1 / 2)
    (hcost : ∀ n : ℕ, 0 < n → ∀ R ∈ descendantsAtDepth Q n,
      matrixNorm (Book.Ch02.sigmaStarInvCoarse (cubeDomain R)
        (anchoredCellCoeff hgamma k (cubeDomain R) ν reverse)) ≤
        K * cubeScaleFactor R ^ (-a))
    (v : H1Function (openCubeSet Q))
    (j : CurrentWithDivergence (⟨openCubeSet Q, isOpen_openCubeSet Q⟩ : Opens (Vec d)))
    (P : BlockVec d) :
    let U := cubeDomain Q
    let A := anchoredCellCoeff hgamma k U ν reverse
    let Z : DoubledField d := ⟨v.grad, fun x i => j.1.1 x i⟩
    |vecDot (averageVec U v.grad) P.2 + vecDot (averageVec U Z.flux) P.1| ≤
      Real.sqrt (blockVecDot P (blockMatVecMul (Book.Ch02.coarseBlockMatrix U A) P)) *
        (Real.sqrt (Book.Ch02.average U (doubledBlockPairingIntegrand U A Z Z)) +
          Real.sqrt (d : ℝ) * Real.sqrt K * cubeScaleFactor Q ^ (1 - a / 2) *
            Real.sqrt (Book.Ch02.average U (fun x => (j.1.2 x) ^ 2))) := by
  let U := cubeDomain Q
  let A := anchoredCellCoeff hgamma k U ν reverse
  let V := (volume (openCubeSet Q)).toReal
  let : IsFiniteMeasure (volumeMeasureOn (openCubeSet Q)) :=
    Domain.instIsFiniteMeasureVolumeMeasureOn U
  have hV : 0 < V := by dsimp only [V]; rw [volume_openCubeSet_toReal]; exact cubeVolume_pos Q
  let Z : DoubledField d := ⟨v.grad, fun x i => j.1.1 x i⟩
  let B := blockVecDot P (blockMatVecMul (Book.Ch02.coarseBlockMatrix U A) P)
  let c := Real.sqrt (d : ℝ) * Real.sqrt K * cubeScaleFactor Q ^ (1 - a / 2)
  obtain ⟨w, ξ, hξ, hξ0, hE⟩ := exists_cellpair_corrector_minimizer Q A P
  let Y : DoubledField d := ⟨fun x => P.1 + w.toH1Function.grad x, fun x => P.2 + ξ x⟩
  let E (X : DoubledField d) := ∫ x in openCubeSet Q, doubledBlockPairingIntegrand U A X X x
  let T := vecDot (averageVec U v.grad) P.2 + vecDot (averageVec U Z.flux) P.1
  let D := ∫ x in openCubeSet Q, (j.1.2 x) ^ 2
  have hEY : E Y = V * B := by
    change B = V⁻¹ * E Y at hE
    rw [hE, ← mul_assoc, mul_inv_cancel₀ hV.ne', one_mul]
  have hZq : MemVectorL2 (openCubeSet Q) Z.flux :=
    (HilbertVec.continuousLinearEquivVec d).toContinuousLinearMap.comp_memLp' (Lp.memLp j.1.1)
  have hYp : MemVectorL2 (openCubeSet Q) Y.potential :=
    (memLp_const P.1).add w.toH1Function.grad_memVectorL2
  have hYq : MemVectorL2 (openCubeSet Q) Y.flux := (memLp_const P.2).add hξ
  have hside : 0 < cubeScaleFactor Q := by unfold cubeScaleFactor; positivity
  have hcube : openCubeSet Q = openCube (cubeCenter Q) (cubeScaleFactor Q) := by
    rw [← ball_cubeCenter_eq_openCubeSet, ball_pi _ (cubeRadius_pos Q)]
    unfold openCube
    simp only [Real.ball_eq_Ioo, show cubeScaleFactor Q / 2 = cubeRadius Q by
      rw [cubeScaleFactor_eq_two_mul_cubeRadius]; ring]
  have hidentity :
      (∫ x in openCubeSet Q, blockVecDot (Z.eval x) (Y.eval x).swap) =
        V * T + ∫ x in openCubeSet Q, j.1.2 x * w.toH1Function.toFun x := by
    let Q₀ : Opens (Vec d) := ⟨openCubeSet Q, isOpen_openCubeSet Q⟩
    have h := integral_cellpair_swapped_eq (Q := Q₀) hside hcube v j w P.1 P.2 hξ hξ0
    exact h
  have hsw : |∫ x in openCubeSet Q, blockVecDot (Z.eval x) (Y.eval x).swap| ≤
      Real.sqrt (E Z) * Real.sqrt (E Y) :=
    abs_integral_cellpair_swap_le U A Z Y v.grad_memVectorL2 hZq hYp hYq
  have hDn : ‖j.1.2‖ = Real.sqrt D := by
    rw [← Real.sqrt_sq (norm_nonneg j.1.2), Lp.norm_def]
    congr 1
    exact toReal_eLpNorm_two_sq_eq_integral_sq (Lp.memLp j.1.2)
  have hwd : |∫ x in openCubeSet Q, j.1.2 x * w.toH1Function.toFun x| ≤
      c * Real.sqrt (E Y) * Real.sqrt D := by
    have he := inner_toScalarL2_eq_integral_mul (U := openCubeSet Q)
      (Lp.memLp j.1.2) w.toH1Function.memL2
    change _ = (∫ x in openCubeSet Q, j.1.2 x * w.toH1Function.toFun x) at he
    rw [← he]
    have hj : toScalarL2 (Lp.memLp j.1.2) = j.1.2 :=
      Lp.ext (coeFn_toScalarL2 (U := openCubeSet Q) (Lp.memLp j.1.2))
    rw [hj]
    have hw := norm_cellpair_corrector_le hgamma k Q ν reverse hK ha ha' hcost w P hξ hξ0
    exact (abs_real_inner_le_norm _ _).trans (by
      rw [hDn, mul_comm (Real.sqrt D)]
      exact mul_le_mul_of_nonneg_right hw (Real.sqrt_nonneg _))
  have hraw : V * |T| ≤ Real.sqrt (E Y) * (Real.sqrt (E Z) + c * Real.sqrt D) := by
    rw [hidentity] at hsw
    calc
      V * |T| = |V * T| := by rw [abs_mul, abs_of_nonneg hV.le]
      _ ≤ |V * T + ∫ x in openCubeSet Q, j.1.2 x * w.toH1Function.toFun x| +
          |∫ x in openCubeSet Q, j.1.2 x * w.toH1Function.toFun x| := by
        let I := ∫ x in openCubeSet Q, j.1.2 x * w.toH1Function.toFun x
        have h := norm_sub_le (V * T + I) I
        simpa only [add_sub_cancel_right, Real.norm_eq_abs] using h
      _ ≤ _ := by
        have h := add_le_add hsw hwd
        exact h.trans_eq (by ring)
  change |T| ≤ Real.sqrt B * (Real.sqrt (V⁻¹ * E Z) + c * Real.sqrt (V⁻¹ * D))
  apply le_of_mul_le_mul_left _ hV
  rw [hEY, Real.sqrt_mul hV.le] at hraw
  rw [Real.sqrt_mul (inv_nonneg.mpr hV.le), Real.sqrt_mul (inv_nonneg.mpr hV.le),
    Real.sqrt_inv]
  have hV₁ := Real.sq_sqrt hV.le
  have hs : Real.sqrt V ≠ 0 := (Real.sqrt_pos.mpr hV).ne'
  have he : V * (Real.sqrt B * ((Real.sqrt V)⁻¹ * Real.sqrt (E Z) +
      c * ((Real.sqrt V)⁻¹ * Real.sqrt D))) =
      Real.sqrt V * Real.sqrt B * (Real.sqrt (E Z) + c * Real.sqrt D) := by
    calc
      _ = (V * (Real.sqrt V)⁻¹) * (Real.sqrt B * (Real.sqrt (E Z) + c * Real.sqrt D)) := by ring
      _ = _ := by
        have hv : V * (Real.sqrt V)⁻¹ = Real.sqrt V := by
          calc
            _ = (Real.sqrt V * Real.sqrt V) * (Real.sqrt V)⁻¹ := by
              rw [← pow_two, hV₁]
            _ = _ := by rw [mul_assoc, mul_inv_cancel₀ hs, mul_one]
        rw [hv]
        ring
  exact hraw.trans_eq he.symm

end SpontaneousStochasticity.Cellpair
