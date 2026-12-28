module

public import Mathlib.Analysis.InnerProductSpace.Dual
import SpontaneousStochasticity.Flux.WeakCompactness

/-! # Weak limits of uniformly bounded stationary approximants

Weak sequential compactness only uses separability of the closed span
of the sequence. The limit preserves the norm bound, and can be paired
with a strongly convergent sequence of tests.
-/

public section

namespace SpontaneousStochasticity.Grad

open Filter
open scoped InnerProductSpace Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Every bounded sequence in a real Hilbert space has a weakly convergent
subsequence with its original uniform norm bound. -/
theorem exists_grad_weak_subseq (v : ℕ → E) (M : ℝ) (hv : ∀ n, ‖v n‖ ≤ M) :
    ∃ (z : E) (φ : ℕ → ℕ), StrictMono φ ∧ ‖z‖ ≤ M ∧
      ∀ L : E →L[ℝ] ℝ, Tendsto (fun n => L (v (φ n))) atTop (𝓝 (L z)) := by
  let S := (Submodule.span ℝ (Set.range v)).topologicalClosure
  have hc : IsClosed (S : Set E) := Submodule.isClosed_topologicalClosure _
  let : CompleteSpace S := hc.completeSpace_coe
  have hsep : TopologicalSpace.IsSeparable (S : Set E) :=
    (Set.countable_range v).isSeparable.span.closure
  let : TopologicalSpace.SeparableSpace S := hsep.separableSpace
  let w (n : ℕ) : S := ⟨v n, Submodule.le_topologicalClosure _ (Submodule.subset_span
    (Set.mem_range_self n))⟩
  obtain ⟨z, φ, hφ, h⟩ := Flux.exists_flux_weaklyConvergent_subsequence w M hv
  refine ⟨z, φ, hφ, ?_, fun L => h (L.comp S.subtypeL)⟩
  have hle : ‖z‖ ^ 2 ≤ ‖z‖ * M := by
    have hz := h (innerSL ℝ z)
    change Tendsto (fun n => ⟪z, w (φ n)⟫_ℝ) atTop (𝓝 ⟪z, z⟫_ℝ) at hz
    rw [real_inner_self_eq_norm_sq] at hz
    refine le_of_tendsto' hz fun n => (real_inner_le_norm _ _).trans ?_
    exact mul_le_mul_of_nonneg_left (hv (φ n)) (norm_nonneg z)
  by_cases hz : ‖z‖ = 0
  · exact hz.trans_le ((norm_nonneg (v 0)).trans (hv 0))
  · rw [pow_two] at hle
    exact (mul_le_mul_iff_right₀ (lt_of_le_of_ne (norm_nonneg z) (Ne.symm hz))).mp hle

omit [CompleteSpace E] in
/-- Uniformly bounded weak convergence can be tested against a sequence
converging strongly in the Hilbert space. -/
theorem tendsto_grad_inner_of_weak_strong {v w : ℕ → E} {F W : E} {M : ℝ}
    (hv : ∀ n, ‖v n‖ ≤ M)
    (hweak : ∀ L : E →L[ℝ] ℝ, Tendsto (fun n => L (v n)) atTop (𝓝 (L F)))
    (hstrong : Tendsto w atTop (𝓝 W)) :
    Tendsto (fun n => ⟪v n, w n⟫_ℝ) atTop (𝓝 ⟪F, W⟫_ℝ) := by
  have h₀ : Tendsto (fun n => ‖w n - W‖) atTop (𝓝 0) := by
    simpa only [sub_self, norm_zero] using (hstrong.sub (tendsto_const_nhds (x := W))).norm
  have he : Tendsto (fun n => ⟪v n, w n - W⟫_ℝ) atTop (𝓝 0) := by
    have hlim : Tendsto (fun n => M * ‖w n - W‖) atTop (𝓝 0) := by
      simpa only [mul_zero] using tendsto_const_nhds.mul h₀
    exact squeeze_zero_norm' (Eventually.of_forall fun n => (norm_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_right (hv n) (norm_nonneg _))) hlim
  have hW := hweak (innerSL ℝ W)
  change Tendsto (fun n => ⟪W, v n⟫_ℝ) atTop (𝓝 ⟪W, F⟫_ℝ) at hW
  have hW' : Tendsto (fun n => ⟪v n, W⟫_ℝ) atTop (𝓝 ⟪F, W⟫_ℝ) := by
    rw [← real_inner_comm F W]
    exact hW.congr' (Eventually.of_forall fun n => real_inner_comm _ _)
  simpa only [zero_add, inner_sub_right, sub_add_cancel] using he.add hW'

end SpontaneousStochasticity.Grad
