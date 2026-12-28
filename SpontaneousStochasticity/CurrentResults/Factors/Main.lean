module

public import SpontaneousStochasticity.CurrentResults.Interfaces.Cells
import SpontaneousStochasticity.CurrentResults.Factors.Budget
import SpontaneousStochasticity.CurrentResults.Factors.Event
import SpontaneousStochasticity.Cellpair.CoarseComparison
import SpontaneousStochasticity.Viscous.Data.Series

/-! # Almost sure cell control on closed dyadic viscosity intervals -/

public section

namespace SpontaneousStochasticity.CurrentResults

open Cellprob Homogenization Homogenization.Book.Ch02 Yaglom
open scoped ENNReal

namespace Factors

variable {d : ℕ} {γ : ℝ} (hg : 0 < γ ∧ γ ≤ (1 : ℝ) / 32)

private theorem compare_cost [NeZero d] (k : OmegaReg d γ) (Q : Homogenization.TriadicCube d)
    (i : ℕ) (ν : PosReal) (hl : (2 : ℝ) ^ (-((i : ℤ) + 1)) ≤ ν.1)
    (hu : ν.1 ≤ (2 : ℝ) ^ (-(i : ℤ))) :
    cellCostAt hg k Q.scale (cubeCenter Q) ν ≤
      2 * cellCostAt hg k Q.scale (cubeCenter Q) (cellDyadicViscosity i) := by
  let ν' := cellDyadicViscosity i
  have hlo : ν'.1 / 2 ≤ ν.1 := by
    refine le_trans (le_of_eq ?_) hl
    change ((2 : ℝ) ^ i)⁻¹ / 2 = (2 : ℝ) ^ (-((i : ℤ) + 1))
    rw [zpow_neg, zpow_add₀ (by norm_num), zpow_natCast, zpow_one, mul_inv, div_eq_mul_inv]
  have hhi : ν.1 ≤ ν'.1 := by
    refine hu.trans_eq ?_
    rw [zpow_neg, zpow_natCast]
    rfl
  have he (v : PosReal) : cellCostAt hg k Q.scale (cubeCenter Q) v =
      matrixNorm (Book.Ch02.sigmaStarInvCoarse (cubeDomain Q)
        (Cellpair.anchoredCellCoeff hg k (cubeDomain Q) v false)) :=
    cellCostAt_eq_signed_cellCost hg k Q v false
  rw [he, he]
  exact (Cellpair.cellpair_coarse_cost_compare_viscosity
    (a := Cellpair.anchoredCellCoeff hg k (cubeDomain Q) ν false)
    (b := Cellpair.anchoredCellCoeff hg k (cubeDomain Q) ν' false)
    ν'.2 hlo hhi (Filter.Eventually.of_forall (Viscous.anchoredStream_skew hg k))
    (Filter.Eventually.of_forall (Cellpair.anchoredCellCoeff_apply hg k (cubeDomain Q) ν false))
    (Filter.Eventually.of_forall (Cellpair.anchoredCellCoeff_apply hg k (cubeDomain Q) ν' false))).2.1

private theorem unweight {M : ℕ+} {n : ℕ} {Q : Homogenization.TriadicCube d}
    (hQ : Q ∈ cellsAt d M n) {a δ b K : ℝ}
    (h : 2 * ((3 : ℝ) ^ (-a * n - δ * M.val) * b) ≤ K) :
    2 * b ≤ (3 : ℝ) ^ (δ * M.val) * K * cubeScaleFactor Q ^ (-a) := by
  let w := (3 : ℝ) ^ (-a * n - δ * M.val)
  have he : w * ((3 : ℝ) ^ (δ * M.val) * cubeScaleFactor Q ^ (-a)) = 1 := by
    unfold w cubeScaleFactor
    rw [← Real.rpow_intCast_mul (by norm_num), scale_of_mem hQ, Int.cast_neg, Int.cast_natCast,
      ← Real.rpow_add (by norm_num), ← Real.rpow_add (by norm_num),
      show -a * n - δ * M.val + (δ * M.val + -(n : ℝ) * -a) = 0 by ring,
      Real.rpow_zero]
  apply le_of_mul_le_mul_left _ (show 0 < w by unfold w; positivity)
  rw [mul_left_comm w 2, mul_right_comm _ K, ← mul_assoc w _ K, he, one_mul]
  exact h

/-- Finiteness of the budget gives the cell bound for either sign throughout
the closed viscosity interval, with the same factor for every root. -/
theorem cell_control [NeZero d] (k : OmegaReg d γ) (a δ : ℝ) (i : ℕ)
    (hfin : dyadicBudget hg k a δ i < ⊤)
    (ν : PosReal) (hl : (2 : ℝ) ^ (-((i : ℤ) + 1)) ≤ ν.1)
    (hu : ν.1 ≤ (2 : ℝ) ^ (-(i : ℤ))) (rev : Bool) (M : ℕ+) :
    CellControl hg (if rev then Gauge.negateOmegaReg k else k) ν M
      ((3 : ℝ) ^ (δ * M.val) * (dyadicBudget hg k a δ i).toReal) a := by
  intro n Q hQ
  refine (compare_cost hg _ Q i ν hl hu).trans (unweight hQ ?_)
  rw [← ENNReal.ofReal_le_iff_le_toReal hfin.ne, ENNReal.ofReal_mul (by norm_num),
    ENNReal.ofReal_ofNat, budget_eq]
  let x : Index d := ⟨M, n, Q, hQ⟩
  exact (mul_le_mul_right (le_iSup₂ (f := fun y r => term hg a δ i y r k) x rev) 2).trans
    le_add_self

end Factors

/-- Proposition 2.13, probabilistic part. One event gives finite factors with
bounded liminf and quadratic growth for all exponent pairs. They control both
signs on every unit or smaller cell in every centred cube. -/
theorem gradientFactors : gradientFactorsStmt := by
  intro d hd c hc
  let : NeZero d := ⟨by omega⟩
  obtain ⟨g, hevent⟩ := Factors.budget_event d hd c hc
  refine ⟨g, ?_⟩
  intro γ h P hP hg
  obtain ⟨B, hB, hfull, hreg, hgood⟩ := hevent γ h P hP
  refine ⟨B, hB, hfull, hreg, ?_⟩
  intro k hk a δ ha _ hδ K
  have hK : GoodFactors K := hgood k hk a δ ha hδ
  exact ⟨hK, fun i => Factors.cell_control hg k a δ i (hK.1 i).2⟩

end SpontaneousStochasticity.CurrentResults
