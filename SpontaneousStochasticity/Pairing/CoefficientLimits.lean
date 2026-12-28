module

public import SpontaneousStochasticity.Pairing.Energy
public import Mathlib.Analysis.Matrix.Normed
import Algsuperdiff.StochasticProcess.Common.Regularity.Freezing.LocalContrast

/-! # Uniform convergence of the local weak coefficients -/

public section

namespace SpontaneousStochasticity.Pairing

open Algsuperdiff.StochasticProcess.Common.Regularity.Freezing
open Homogenization MeasureTheory Filter Set
open scoped ENNReal Topology Matrix.Norms.Elementwise

variable {d : ℕ} {U : Set (Vec d)}

theorem pairing_coeff_aeStronglyMeasurable (hU : MeasurableSet U)
    (ν : ℝ) (k : PairingSkewField U) :
    AEStronglyMeasurable (fun x => ν • (1 : Mat d) + pairingSkewExtension k x) (volume.restrict U) := by
  let T : Mat d → (Fin d → Fin d → ℝ) := fun A i j => A i j
  have hc : ContinuousOn (fun x => T (ν • (1 : Mat d) + pairingSkewExtension k x)) U :=
    continuousOn_const.add ((continuousOn_pairingSkewExtension k).mono subset_closure)
  exact hc.aestronglyMeasurable hU

theorem pairing_continuous_adjoint :
    Continuous (pairingAdjoint : PairingSkewField U → PairingSkewField U) :=
  (continuous_subtype_val.neg).subtype_mk _

theorem pairing_viscous_transpose (ν : ℝ) (k : PairingSkewField U) (x : Vec d) :
    matTranspose (ν • (1 : Mat d) + pairingSkewExtension k x) =
      ν • (1 : Mat d) + pairingSkewExtension (pairingAdjoint k) x := by
  classical
  have hk : pairingSkewExtension (pairingAdjoint k) x = -pairingSkewExtension k x := by
    by_cases hx : x ∈ closure U <;> simp [pairingSkewExtension, pairingAdjoint, hx]
  rw [hk, ← pairingSkewExtension_skew k x]
  ext i j
  change ν * (1 : Mat d) j i + pairingSkewExtension k x j i =
    ν * (1 : Mat d) i j + pairingSkewExtension k x j i
  simp only [Matrix.one_apply, eq_comm (a := j)]

/-- A uniformly convergent sequence of skew coefficients has one operator bound
for all its members and the limit, and the difference bounds tend to zero. -/
theorem exists_pairing_coefficient_bounds [CompactSpace (closure U)]
    (ν : ℝ) (k : ℕ → PairingSkewField U) (K : PairingSkewField U)
    (hk : Tendsto k atTop (𝓝 K)) :
    ∃ (B : ℝ) (δ : ℕ → ℝ), 0 ≤ B ∧ (∀ n, 0 ≤ δ n) ∧ Tendsto δ atTop (𝓝 0) ∧
      (∀ n x, ‖HilbertVec.applyMat ((k n).1 x)‖ ≤ B) ∧
      (∀ x, ‖HilbertVec.applyMat (K.1 x)‖ ≤ B) ∧
      (∀ n x, ‖HilbertVec.applyMat (ν • (1 : Mat d) + pairingSkewExtension (k n) x)‖ ≤
        ‖HilbertVec.applyMat (ν • (1 : Mat d))‖ + B) ∧
      (∀ x, ‖HilbertVec.applyMat (ν • (1 : Mat d) + pairingSkewExtension K x)‖ ≤
        ‖HilbertVec.applyMat (ν • (1 : Mat d))‖ + B) ∧
      (∀ n x, ‖HilbertVec.applyMat ((ν • (1 : Mat d) + pairingSkewExtension (k n) x) -
        (ν • (1 : Mat d) + pairingSkewExtension K x))‖ ≤ δ n) := by
  classical
  let A := matrixToHilbertOperator (d := d)
  let T : C(closure U, Mat d) →L[ℝ] C(closure U, HilbertVec d →L[ℝ] HilbertVec d) :=
    A.compLeftContinuous ℝ (closure U)
  have ht : Tendsto (fun n => (k n).1) atTop (𝓝 K.1) :=
    (continuous_subtype_val.tendsto K).comp hk
  have ht' := (T.continuous.tendsto K.1).comp ht
  let δ := fun n => ‖T (k n).1 - T K.1‖
  have hcSub : Continuous (fun g : C(closure U, HilbertVec d →L[ℝ] HilbertVec d) => g - T K.1) :=
    continuous_id.sub continuous_const
  have hc₀ : Continuous (fun g : C(closure U, HilbertVec d →L[ℝ] HilbertVec d) => ‖g‖) := by
    change Continuous (fun g : C(closure U, HilbertVec d →L[ℝ] HilbertVec d) => dist g 0)
    exact continuous_id.dist continuous_const
  have hc := hc₀.comp hcSub
  have hδ : Tendsto δ atTop (𝓝 0) := by
    have hh := (hc.tendsto (T K.1)).comp ht'
    have hzero : ‖(0 : C(closure U, HilbertVec d →L[ℝ] HilbertVec d))‖ = 0 :=
      dist_self (0 : C(closure U, HilbertVec d →L[ℝ] HilbertVec d))
    simpa only [Function.comp_def, sub_self, hzero] using hh
  have htNorm := (hc₀.tendsto (T K.1)).comp ht'
  obtain ⟨M, hM⟩ := htNorm.bddAbove_range
  let B := max (max M ‖T K.1‖) 0
  have hB : 0 ≤ B := le_max_right _ _
  have hb (g : PairingSkewField U) (hg : ‖T g.1‖ ≤ B) (x : closure U) :
      ‖HilbertVec.applyMat (g.1 x)‖ ≤ B :=
    ((T g.1).norm_coe_le_norm x).trans hg
  have hkN (n : ℕ) : ‖T (k n).1‖ ≤ B :=
    (hM (mem_range_self n)).trans ((le_max_left _ _).trans (le_max_left _ _))
  have hKN : ‖T K.1‖ ≤ B := (le_max_right _ _).trans (le_max_left _ _)
  have hab (g : PairingSkewField U) (hg : ‖T g.1‖ ≤ B) (x : Vec d) :
      ‖HilbertVec.applyMat (ν • (1 : Mat d) + pairingSkewExtension g x)‖ ≤
        ‖HilbertVec.applyMat (ν • (1 : Mat d))‖ + B := by
    change ‖A (ν • (1 : Mat d) + pairingSkewExtension g x)‖ ≤ ‖A (ν • (1 : Mat d))‖ + B
    rw [map_add]
    refine (norm_add_le _ _).trans (add_le_add_right ?_ _)
    by_cases hx : x ∈ closure U
    · rw [pairingSkewExtension, dite_eq_left hx]
      exact hb g hg ⟨x, hx⟩
    · rw [pairingSkewExtension, dite_eq_right hx, map_zero, norm_zero]
      exact hB
  have hδ₀ (n : ℕ) : 0 ≤ δ n := dist_nonneg
  refine ⟨B, δ, hB, hδ₀, hδ,
    fun n => hb (k n) (hkN n), hb K hKN, fun n => hab (k n) (hkN n), hab K hKN, ?_⟩
  intro n x
  change ‖A ((ν • (1 : Mat d) + pairingSkewExtension (k n) x) -
    (ν • (1 : Mat d) + pairingSkewExtension K x))‖ ≤ δ n
  rw [add_sub_add_left_eq_sub]
  by_cases hx : x ∈ closure U
  · rw [pairingSkewExtension, dite_eq_left hx, pairingSkewExtension, dite_eq_left hx]
    rw [map_sub]
    exact (T (k n).1 - T K.1).norm_coe_le_norm ⟨x, hx⟩
  · rw [pairingSkewExtension, dite_eq_right hx, pairingSkewExtension, dite_eq_right hx,
      sub_self, map_zero, norm_zero]
    exact hδ₀ n

end SpontaneousStochasticity.Pairing
