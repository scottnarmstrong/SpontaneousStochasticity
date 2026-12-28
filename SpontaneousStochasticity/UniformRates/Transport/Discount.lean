module

public import SpontaneousStochasticity.UniformRates.Transport.Bounds
import SpontaneousStochasticity.UniformRates.Transport.Distance
import SpontaneousStochasticity.Closed.DiscountStability

/-! # Changing the discount in a two-viscosity estimate -/

public section

namespace SpontaneousStochasticity.UniformRates.Transport

open Homogenization MeasureTheory Resolvent Set
open DivergenceFormProcess.Form ZeroTraceSobolev

variable {d : ℕ} [NeZero d] {γ : ℝ} (hg : 0 < γ ∧ γ ≤ (1 : ℝ) / 32)
  (j : OmegaReg d γ) (z : Vec d) (r : ℝ) (μ ν l lam : Ioi (0 : ℝ))

private theorem resolvent_identity (f : ScalarL2 (openCube z r)) :
    R hg j z r μ lam f - R hg j z r μ l f =
      (l.val - lam.val) • R hg j z r μ lam (R hg j z r μ l f) := by
  simp only [R_apply]
  exact Closed.closedCube_discountIdentity hg j z r μ lam l f

/-- The factor on the left changes the first viscosity's discount and
the factor on the right changes the second one's. -/
theorem factor_difference :
    let A (t : Ioi (0 : ℝ)) :=
      ContinuousLinearMap.id ℝ _ + (l.val - lam.val) • R hg j z r t lam
    R hg j z r μ lam - R hg j z r ν lam =
      (A μ).comp ((R hg j z r μ l - R hg j z r ν l).comp (A ν)) := by
  intro A
  have left (f : ScalarL2 (openCube z r)) :
      A μ (R hg j z r μ l f) = R hg j z r μ lam f := by
    change R hg j z r μ l f + (l.val - lam.val) •
      R hg j z r μ lam (R hg j z r μ l f) = _
    rw [← resolvent_identity, add_sub_cancel]
  have right (f : ScalarL2 (openCube z r)) :
      R hg j z r ν l (A ν f) = R hg j z r ν lam f := by
    change R hg j z r ν l (f + (l.val - lam.val) • R hg j z r ν lam f) = _
    rw [map_add, map_smul, ← neg_sub lam.val, neg_smul, ← resolvent_identity,
      ← sub_eq_add_neg, sub_sub_cancel]
  apply ContinuousLinearMap.ext
  intro f
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, sub_apply,
    sub_apply, map_sub, left, right]
  change _ = R hg j z r μ lam (f + (l.val - lam.val) • R hg j z r ν lam f) -
    (R hg j z r ν lam f + (l.val - lam.val) • R hg j z r μ lam (R hg j z r ν lam f))
  rw [map_add, map_smul, add_sub_add_right_eq_sub]

/-- At every positive discount the two scalar estimates hold with
a common constant for both signs and the original exponent. -/
theorem change_discount {hd : 2 ≤ d} {hr : 0 < r} {p : ℝ}
    (h : cubeCauchy hd hg j z hr l p) :
    ∃ K : ℝ, 0 < K ∧ ∀ (b : Bool) (μ ν : Ioi (0 : ℝ)), μ ≤ ν → ν.val ≤ 1 →
      let w := if b then killedNegateSample j else j
      Bounds (R hg w z r μ lam - R hg w z r ν lam) (K * ν.val ^ p) := by
  obtain ⟨C, hC, hc⟩ := h
  let B := 1 + |l.val - lam.val| * lam.val⁻¹
  have hB : 0 < B := add_pos_of_pos_of_nonneg one_pos
    (mul_nonneg (abs_nonneg _) (inv_pos.mpr lam.2).le)
  refine ⟨B * (C * B), mul_pos hB (mul_pos hC hB), ?_⟩
  intro b μ ν hμν hν w
  have hm := bounds_of_distance hd hg w z hr μ ν l
    (mul_pos hC (Real.rpow_pos_of_pos ν.2 p)) (hc b μ ν hμν hν)
  have hl := (bounds_R hg w z r μ lam).shift (l.val - lam.val)
  have hr' := (bounds_R hg w z r ν lam).shift (l.val - lam.val)
  rw [factor_difference hg w z r μ ν l lam,
    show B * (C * B) * ν.val ^ p = B * ((C * ν.val ^ p) * B) by ring]
  exact hl.comp (hm.comp hr')

end SpontaneousStochasticity.UniformRates.Transport
