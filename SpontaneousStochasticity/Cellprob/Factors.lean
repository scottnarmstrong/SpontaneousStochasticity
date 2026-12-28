module

public import SpontaneousStochasticity.Cellpair.AnchoredCoefficient
public import SpontaneousStochasticity.Gauge.Cutoff
public import Homogenization.Ambient.HilbertFinite

/-! # Countable factors for the local current estimate

The suprema are taken in the extended nonnegative reals. Their finiteness
on the common probability-one event is a separate assertion.
-/

public section

namespace SpontaneousStochasticity.Cellprob

open Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Section3.Cutoff
open scoped ENNReal

/-- All descendants, including the root, indexed by depth and cell. -/
abbrev CellIndex {d : ℕ} (Q : Homogenization.TriadicCube d) :=
  Σ n : ℕ, {D // D ∈ descendantsAtDepth Q n}

/-- The cube average of the difference between the anchored and stationary
cutoff streams at the top scale. -/
@[expose] noncomputable def cellGauge {d : ℕ} {gamma : ℝ}
    (hg : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32) (j : OmegaReg d gamma)
    (Q : Homogenization.TriadicCube d) : Mat d :=
  averageMat (cubeDomain Q) (fun x =>
    anchoredStream hg j x - cutoff Q.scale (Gauge.cutoffSampleOfOmegaReg hg.1 j) x)

/-- The weighted supremum of full matrix norms for the two stream signs. -/
@[expose] noncomputable def cellMatrixFactor {d : ℕ} {gamma : ℝ}
    (hg : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32) (j : OmegaReg d gamma)
    (Q : Homogenization.TriadicCube d) (nu : {v : ℝ // 0 < v}) : ℝ≥0∞ :=
  ⨆ reverse : Bool, ⨆ D : CellIndex Q,
    ENNReal.ofReal ((cubeScaleFactor D.2.1) ^ (1 / 2 : ℝ) *
      ‖HilbertBlockVec.applyBlockMat (Book.Ch02.coarseBlockMatrix (cubeDomain D.2.1)
        (Cellpair.anchoredCellCoeff hg j (cubeDomain D.2.1) nu reverse))‖)

/-- The full-stream cost supremum with the exponent increment `eta`. -/
@[expose] noncomputable def cellCostFactor {d : ℕ} {gamma : ℝ}
    (hg : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32) (j : OmegaReg d gamma)
    (Q : Homogenization.TriadicCube d) (nu : {v : ℝ // 0 < v}) (eta : ℝ) : ℝ≥0∞ :=
  1 ⊔ ⨆ D : CellIndex Q, ⨆ reverse : Bool,
    ENNReal.ofReal ((cubeScaleFactor D.2.1) ^ (gamma + eta) *
      matrixNorm (Book.Ch02.sigmaStarInvCoarse (cubeDomain D.2.1)
        (Cellpair.anchoredCellCoeff hg j (cubeDomain D.2.1) nu reverse)))

/-- The upper viscosity in dyadic interval `i`. -/
@[expose] noncomputable def cellDyadicViscosity (i : ℕ) : {v : ℝ // 0 < v} :=
  ⟨((2 : ℝ) ^ i)⁻¹, inv_pos.mpr (pow_pos (by norm_num) _)⟩

/-- The common factor for the entire dyadic interval, for both signs of the stream. -/
@[expose] noncomputable def cellDyadicFactor {d : ℕ} {gamma : ℝ}
    (hg : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32) (j : OmegaReg d gamma)
    (Q : Homogenization.TriadicCube d) (i : ℕ) : ℝ≥0∞ :=
  (2 * (d : ℝ≥0∞) ^ 2) *
    (ENNReal.ofReal ((1 + matrixNorm (cellGauge hg j Q)) ^ 2) +
      cellMatrixFactor hg j Q (cellDyadicViscosity i) +
      cellCostFactor hg j Q (cellDyadicViscosity i) (gamma / 4))

end SpontaneousStochasticity.Cellprob
