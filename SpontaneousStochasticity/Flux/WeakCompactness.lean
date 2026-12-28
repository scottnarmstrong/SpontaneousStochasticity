module

public import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.Normed.Module.WeakDual

/-!
# Weak sequential compactness in Hilbert spaces

Ported from nitromannitol/algebraic_superdiff@880be9a90376a8fcf233b71d2716d55be46e9b5f:
Algsuperdiff/StochasticProcess/Common/DivergenceForm/PenalizationLimit.lean
-/

public section

namespace SpontaneousStochasticity.Flux

open Filter

/-- A norm-bounded sequence in a separable real Hilbert space has a subsequence
converging against every continuous linear functional. -/
theorem exists_flux_weaklyConvergent_subsequence
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [TopologicalSpace.SeparableSpace H]
    (s : ℕ → H) (M : ℝ) (hM : ∀ n, ‖s n‖ ≤ M) :
    ∃ z : H, ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∀ L : H →L[ℝ] ℝ, Tendsto (fun n => L (s (φ n))) atTop (nhds (L z)) := by
  let ds : ℕ → WeakDual ℝ H := fun n =>
    StrongDual.toWeakDual (InnerProductSpace.toDual ℝ H (s n))
  have hmem : ∀ n, ds n ∈ WeakDual.toStrongDual ⁻¹'
      Metric.closedBall (0 : StrongDual ℝ H) M := by
    intro n
    change dist (WeakDual.toStrongDual (ds n)) 0 ≤ M
    rw [dist_zero_right]
    change ‖InnerProductSpace.toDual ℝ H (s n)‖ ≤ M
    simpa only [LinearIsometryEquiv.norm_map] using hM n
  obtain ⟨b, -, φ, hφ, hb⟩ :=
    WeakDual.isSeqCompact_closedBall ℝ H (0 : StrongDual ℝ H) M hmem
  let z : H := (InnerProductSpace.toDual ℝ H).symm (WeakDual.toStrongDual b)
  refine ⟨z, φ, hφ, fun L => ?_⟩
  let v : H := (InnerProductSpace.toDual ℝ H).symm L
  have heq (u : H) : InnerProductSpace.toDual ℝ H u v = L u := by
    rw [InnerProductSpace.toDual_apply_apply, real_inner_comm]
    exact InnerProductSpace.toDual_symm_apply
  have hev := ((WeakDual.eval_continuous v).tendsto b).comp hb
  change Tendsto (fun n => ds (φ n) v) atTop (nhds (b v)) at hev
  have hbv : b v = L z := by
    rw [← heq]
    rw [show (InnerProductSpace.toDual ℝ H) z = WeakDual.toStrongDual b from
      (InnerProductSpace.toDual ℝ H).apply_symm_apply _]
    rfl
  simpa only [ds, StrongDual.coe_toWeakDual, heq, hbv] using hev

end SpontaneousStochasticity.Flux
