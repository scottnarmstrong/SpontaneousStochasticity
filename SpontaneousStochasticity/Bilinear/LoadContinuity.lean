module

public import SpontaneousStochasticity.Pairing.Basic
import SpontaneousStochasticity.Perturb.HolderCalculus
import Mathlib.Topology.MetricSpace.Holder

/-! # Continuity of the Hölder load representatives -/

public section

namespace SpontaneousStochasticity.Bilinear

open Homogenization MeasureTheory Pairing Perturb Set
open scoped ENNReal NNReal

/-- A finite Euclidean Hölder seminorm gives a continuous load
representative on the same carrier. -/
theorem bilinear_continuousOn_of_finite_holder {d : ℕ} {U : Set (Vec d)}
    {E : Type*} [NormedAddCommGroup E] {α : ℝ} (hα : 0 < α)
    {g : Vec d → E} (hg : pairingHolderSeminormOn U α g < ∞) : ContinuousOn g U := by
  let G := (pairingHolderSeminormOn U α g).toReal
  let K : ℝ≥0 := ⟨G * (d : ℝ) ^ α, by dsimp only [G]; positivity⟩
  let a : ℝ≥0 := ⟨α, hα.le⟩
  have h : HolderOnWith K a g U := by
    intro x hx y hy
    rw [edist_dist, edist_dist, dist_eq_norm (g x) (g y)]
    change ENNReal.ofReal ‖g x - g y‖ ≤ (K : ℝ≥0∞) * ENNReal.ofReal (dist x y) ^ α
    rw [← ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_rpow_of_nonneg dist_nonneg hα.le,
      ← ENNReal.ofReal_mul K.coe_nonneg]
    apply ENNReal.ofReal_le_ofReal
    have hdist : euclideanDist x y ≤ (d : ℝ) * dist x y := by
      rw [euclideanDist, euclideanNorm_eq_norm_ofVec, dist_eq_norm]
      exact HilbertVec.norm_ofVec_le_mul_norm _
    calc
      _ ≤ G * euclideanDist x y ^ α := perturb_pair_norm_le hg hx hy
      _ ≤ G * ((d : ℝ) * dist x y) ^ α :=
        mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow (euclideanDist_nonneg _ _) hdist hα.le) ENNReal.toReal_nonneg
      _ = _ := by
        rw [Real.mul_rpow (Nat.cast_nonneg _) dist_nonneg, ← mul_assoc]
        rfl
  exact h.continuousOn hα

end SpontaneousStochasticity.Bilinear
