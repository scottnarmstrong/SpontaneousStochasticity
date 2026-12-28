module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Topology.Instances.ENNReal.Lemmas
import SpontaneousStochasticity.CurrentResults.Limits.Diagonal
import SpontaneousStochasticity.Current.WeakBounds
import SpontaneousStochasticity.Grad.WeakLimits

/-! # Weak lower bound by testing the load and the vector residual -/

public section

namespace SpontaneousStochasticity.CurrentResults.Limits

open Filter ContinuousLinearMap
open scoped ENNReal Topology

variable {H V : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]

/-- Test the weakly converging loads against the moving adjoint resolvents. -/
theorem weak_resolvent {p : ℕ → H} {p₀ : H} {R : ℕ → H →L[ℝ] H} {R₀ : H →L[ℝ] H}
    (hp : ∀ h, Tendsto (fun n => inner ℝ h (p n)) atTop (𝓝 (inner ℝ h p₀)))
    (hR : Tendsto R atTop (𝓝 R₀)) (h : H) :
    Tendsto (fun n => inner ℝ (R n (p n)) h) atTop (𝓝 (inner ℝ (R₀ p₀) h)) := by
  obtain ⟨_, _, hb⟩ := Current.current_weak_norm_bounded p p₀ hp
  have hw (L : H →L[ℝ] ℝ) : Tendsto (fun n => L (p n)) atTop (𝓝 (L p₀)) := by
    obtain ⟨x, rfl⟩ := (InnerProductSpace.toDual ℝ H).surjective L
    exact hp x
  have ha : Tendsto (fun n => (R n).adjoint) atTop (𝓝 R₀.adjoint) :=
    (adjoint.continuous.tendsto R₀).comp hR
  simpa only [adjoint_inner_right] using
    Grad.tendsto_grad_inner_of_weak_strong hb hw (tendsto_apply ha h)

/-- The quadratic value of the product with the adjoint is the squared norm
of the residual test. -/
theorem adjoint_square {T : V →L[ℝ] H} {D : H →L[ℝ] H}
    (hT : T.comp T.adjoint = D) (h : H) :
    ‖T.adjoint h‖ ^ 2 = inner ℝ h (D h) := by
  rw [← real_inner_self_eq_norm_sq, adjoint_inner_left, ← hT, comp_apply]

private theorem tangent_bound {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (x y : E) : 2 * inner ℝ x y - ‖y‖ ^ 2 ≤ ‖x‖ ^ 2 := by
  have h := sq_nonneg ‖x - y‖
  rw [norm_sub_sq_real] at h
  linarith

/-- Proposition 10.5, Step 1. Take positive parts of the two lower bounds
separately before passing to the limit. The supremum may be infinite. -/
theorem lower_bound {c : ℝ} (hc : 0 ≤ c)
    {p : ℕ → H} {p₀ q : H} {b : ℕ → V} {T : ℕ → V →L[ℝ] H}
    {A : ℕ → H →L[ℝ] H} {D : H →L[ℝ] H}
    (hp : ∀ h, Tendsto (fun n => inner ℝ h (p n)) atTop (𝓝 (inner ℝ h p₀)))
    (hq : ∀ h, Tendsto (fun n => inner ℝ (T n (b n)) h) atTop (𝓝 (inner ℝ q h)))
    (hT : ∀ n, (T n).comp (T n).adjoint = A n) (hA : Tendsto A atTop (𝓝 D)) :
    ENNReal.ofReal (c * ‖p₀‖ ^ 2) + (⨆ h, ENNReal.ofReal (2 * inner ℝ q h - inner ℝ h (D h))) ≤
      liminf (fun n => ENNReal.ofReal (c * ‖p n‖ ^ 2 + ‖b n‖ ^ 2)) atTop := by
  rw [ENNReal.add_iSup]
  refine iSup_le fun h => ?_
  have hload : Tendsto (fun n => c * (2 * inner ℝ p₀ (p n) - ‖p₀‖ ^ 2)) atTop
      (𝓝 (c * ‖p₀‖ ^ 2)) := by
    have ht := (((hp p₀).const_mul 2).sub_const (‖p₀‖ ^ 2)).const_mul c
    rw [real_inner_self_eq_norm_sq, show 2 * ‖p₀‖ ^ 2 - ‖p₀‖ ^ 2 = ‖p₀‖ ^ 2 by ring] at ht
    exact ht
  have htest : Tendsto (fun n => 2 * inner ℝ (T n (b n)) h - inner ℝ h (A n h))
      atTop (𝓝 (2 * inner ℝ q h - inner ℝ h (D h))) :=
    ((hq h).const_mul 2).sub (tendsto_const_nhds.inner (tendsto_apply hA h))
  rw [← ((ENNReal.tendsto_ofReal hload).add (ENNReal.tendsto_ofReal htest)).liminf_eq]
  refine liminf_le_liminf (Eventually.of_forall fun n => ?_)
  rw [ENNReal.ofReal_add (mul_nonneg hc (sq_nonneg _)) (sq_nonneg _)]
  refine add_le_add (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ hc))
    (ENNReal.ofReal_le_ofReal ?_)
  · rw [real_inner_comm]
    exact tangent_bound (p n) p₀
  · rw [← adjoint_square (hT n), ← adjoint_inner_right]
    exact tangent_bound (b n) ((T n).adjoint h)

end SpontaneousStochasticity.CurrentResults.Limits
