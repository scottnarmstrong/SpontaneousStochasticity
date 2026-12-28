module

public import SpontaneousStochasticity.Radial.Mollifier
public import SpontaneousStochasticity.EuclideanProjection.Extension
public import SpontaneousStochasticity.CoarseObservables.Model
public import SpontaneousStochasticity.Blocks.Fields
public import SpontaneousStochasticity.Blocks.FieldClass
public import SpontaneousStochasticity.EuclideanProjection.Exhaustion
public import SpontaneousStochasticity.Grad.PotentialSpace
public import SpontaneousStochasticity.Statements.Defs.TriadicCube
public import SpontaneousStochasticity.Shell.Restrictions
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import SpontaneousStochasticity.Classical.CubeGeometry

/-! # The fixed radial test kernel and clipping bump -/

public section

namespace SpontaneousStochasticity.Energy

open Homogenization MeasureTheory Algsuperdiff.Section4.Provider.ExcessDecay.Schauder
open scoped NNReal

/-- A smooth mass-one radial kernel supported strictly inside the
Euclidean half-unit ball. The choice is independent of all block
parameters. -/
theorem exists_block_radial_kernel (d : ℕ) :
    ∃ ζ : Vec d → ℝ, ContDiff ℝ (⊤ : ℕ∞) ζ ∧ HasCompactSupport ζ ∧
      (∀ x, 0 ≤ ζ x) ∧ (∀ {x y}, euclideanNorm x = euclideanNorm y → ζ x = ζ y) ∧
      tsupport ζ ⊆ {x | euclideanNorm x < (1 / 2 : ℝ)} ∧
      (∫ x, ζ x) = 1 := by
  let E := EuclideanSpace ℝ (Fin d)
  let f (x : E) := Real.smoothTransition (1 - 16 * ‖x‖ ^ 2)
  have hf : ContDiff ℝ (⊤ : ℕ∞) f :=
    Real.smoothTransition.contDiff.comp (contDiff_const.sub (contDiff_const.mul (contDiff_norm_sq ℝ)))
  have hnn (x : E) : 0 ≤ f x := Real.smoothTransition.nonneg _
  have hs : tsupport f ⊆ Metric.closedBall (0 : E) (1 / 4) := by
    refine closure_minimal ?_ Metric.isClosed_closedBall
    intro x hx
    by_contra hx'
    have hnx : (1 / 4 : ℝ) < ‖x‖ := by
      simpa only [Metric.mem_closedBall, dist_zero_right, not_le] using hx'
    exact hx (Real.smoothTransition.zero_of_nonpos (by nlinarith only [hnx, sq_nonneg (‖x‖ - 1 / 4)]))
  have hcs : HasCompactSupport f := (isCompact_closedBall _ _).of_isClosed_subset isClosed_closure hs
  have hf0 : f 0 = 1 := by
    dsimp only [f]
    rw [norm_zero, zero_pow (by norm_num), mul_zero, sub_zero, Real.smoothTransition.one]
  have hi : Integrable f := hf.continuous.integrable_of_hasCompactSupport hcs
  have hI : 0 < ∫ x, f x := by
    apply (integral_pos_iff_support_of_nonneg hnn hi).mpr
    have hmem : (0 : E) ∈ Function.support f := by rw [Function.mem_support, hf0]; norm_num
    exact hf.continuous.isOpen_support.measure_pos volume ⟨0, hmem⟩
  let I := ∫ x, f x
  let ζE (x : E) := f x / I
  have hζE : ContDiff ℝ (⊤ : ℕ∞) ζE := hf.div_const _
  have hzE : HasCompactSupport ζE := by
    have he : ζE = f * (fun _ => I⁻¹) := funext fun _ => div_eq_mul_inv _ _
    exact he.symm ▸ hcs.mul_right
  let ζ := ζE ∘ (toEuc : Vec d → E)
  have hcζ : ContDiff ℝ (⊤ : ℕ∞) ζ := hζE.comp (toEuc (d := d)).contDiff
  have hsupport : tsupport ζ ⊆ {x | euclideanNorm x < (1 / 2 : ℝ)} := by
    rw [show tsupport ζ = toEuc ⁻¹' tsupport ζE from
      tsupport_comp_eq_preimage ζE (toEuc (d := d)).toHomeomorph]
    intro x hx
    change toEuc x ∈ tsupport ζE at hx
    have hx' : toEuc x ∈ tsupport f := tsupport_mul_subset_left
      (f := f) (g := fun _ => I⁻¹) (by simpa only [ζE, div_eq_mul_inv] using hx)
    have hbound := hs hx'
    rw [Metric.mem_closedBall, dist_zero_right] at hbound
    change euclideanNorm x < _
    rw [euclideanNorm_eq_norm_ofVec]
    exact hbound.trans_lt (by norm_num)
  refine ⟨ζ, hcζ, hzE.comp_homeomorph (toEuc (d := d)).toHomeomorph,
    fun x => div_nonneg (hnn _) hI.le, ?_, hsupport, ?_⟩
  · intro x y he
    have he' : ‖toEuc x‖ = ‖toEuc y‖ := by
      change ‖HilbertVec.ofVec x‖ = ‖HilbertVec.ofVec y‖
      simpa only [euclideanNorm_eq_norm_ofVec] using he
    change f (toEuc x) / I = f (toEuc y) / I
    simp only [f, he']
  · change (∫ x, ζE (toEuc x)) = 1
    rw [(measurePreserving_toEuc d).integral_comp (measurableEmbedding_toEuc d) ζE]
    simp_rw [ζE, div_eq_mul_inv, integral_mul_const]
    exact mul_inv_cancel₀ hI.ne'

end SpontaneousStochasticity.Energy
