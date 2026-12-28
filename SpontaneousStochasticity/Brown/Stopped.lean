module

public import MarkovProcess.Trajectory.DiscountedDynkin

/-!
# Stopped discounted generator tests

Optional stopping for the discounted Dynkin process gives the formula with
the source convention `λu - Lu` for the load.
-/

public section

namespace SpontaneousStochasticity.Brown

open MarkovProcess MeasureTheory
open MarkovProcess.SubMarkovKernelSemigroup
open scoped NNReal ZeroAtInfty

variable {α : Type*} [MetricSpace α] [CompleteSpace α] [MeasurableSpace α] [BorelSpace α]
  [SecondCountableTopology α] [LocallyCompactSpace α] [Nonempty α]
  {P : SubMarkovKernelSemigroup α}

/-- The expectation form of discounted Dynkin at any bounded stopping time,
with the time integral on the right in the Dirichlet sign convention. -/
theorem brownian_stopped_discounted_generator
    (hP : P.IsConservative) (hF : P.IsFellerKernelSemigroup) (hK : P.KolmogorovRegular hP)
    (u : hF.c0Semigroup.generatorDomain) (lam : ℝ)
    (S : ContinuousPath α → NNReal)
    (hS : IsStoppingTime (ContinuousPath.canonicalFiltration (alpha := α))
      (fun p => (S p : WithTop NNReal))) {t : NNReal} (ht : ∀ p, S p ≤ t) (x : α) :
    (u : C₀(α, ℝ)) x =
      ∫ p, Real.exp (-lam * (S p : ℝ)) * (u : C₀(α, ℝ)) (p (S p)) +
        (∫ s in (0 : ℝ)..(S p : ℝ),
          Real.exp (-lam * s) *
            (lam • (u : C₀(α, ℝ)) - hF.c0Semigroup.generator u) (p (Real.toNNReal s)))
          ∂IsConservative.continuousProcess P hP x := by
  rw [← hF.integral_discountedDynkinProcess_stoppingTime hP hK u lam S hS ht x]
  apply integral_congr_ae
  filter_upwards with p
  rw [hF.discountedDynkinProcess_apply, sub_eq_add_neg, ← intervalIntegral.integral_neg]
  congr 1
  apply intervalIntegral.integral_congr
  intro s _
  simp only [ZeroAtInftyContinuousMap.sub_apply, ZeroAtInftyContinuousMap.smul_apply,
    smul_eq_mul]
  ring

end SpontaneousStochasticity.Brown
