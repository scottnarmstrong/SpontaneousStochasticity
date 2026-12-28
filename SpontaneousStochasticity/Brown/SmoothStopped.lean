module

public import SpontaneousStochasticity.Brown.Generator
public import SpontaneousStochasticity.Brown.HeatPathLaw
public import SpontaneousStochasticity.Brown.Stopped

/-!
# Stopped Brownian generator tests

Use the generator on smooth compact tests and the identification of the
canonical heat process with the Brownian path law.
-/

public section

namespace SpontaneousStochasticity.Brown

open Homogenization MarkovProcess MarkovProcess.SubMarkovKernelSemigroup MeasureTheory
open scoped NNReal ZeroAtInfty

variable {d : ℕ}

/-- The stopped discounted identity for a smooth compact test under Brownian motion. -/
theorem brownian_stopped_discounted_laplacian (sigma : Set.Ioi (0 : ℝ))
    (φ : Vec d → ℝ) (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hc : HasCompactSupport φ)
    (lam : ℝ) (S : ContinuousPath (Vec d) → NNReal)
    (hS : IsStoppingTime (ContinuousPath.canonicalFiltration (alpha := Vec d))
      (fun p => (S p : WithTop NNReal))) {t : NNReal} (ht : ∀ p, S p ≤ t) (x : Vec d) :
    φ x =
      ∫ p, Real.exp (-lam * (S p : ℝ)) * φ (p (S p)) +
        (∫ s in (0 : ℝ)..(S p : ℝ), Real.exp (-lam * s) *
          (lam * φ (p (Real.toNNReal s)) - sigma.1 * euclideanCoordLaplacian φ (p (Real.toNNReal s))))
          ∂(brownianPathLaw sigma x).toMeasure := by
  let f : C₀(Vec d, ℝ) := ⟨⟨φ, hφ.continuous⟩, hc.is_zero_at_infty⟩
  let hF := brownianHeat_isFeller sigma (d := d)
  let u : hF.c0Semigroup.generatorDomain :=
    ⟨f, brownianHeat_mem_generatorDomain sigma f hφ hc⟩
  have h := brownian_stopped_discounted_generator (brownianHeatSemigroup_isConservative sigma)
    hF (brownianHeat_kolmogorovRegular sigma) u lam S hS ht x
  rw [brownianPathLaw_eq_continuousProcess]
  refine h.trans (integral_congr_ae ?_)
  filter_upwards with p
  congr 1
  apply intervalIntegral.integral_congr
  intro s _
  dsimp only
  rw [ZeroAtInftyContinuousMap.sub_apply, ZeroAtInftyContinuousMap.smul_apply, smul_eq_mul]
  have hg (y : Vec d) : hF.c0Semigroup.generator u y = sigma.1 * euclideanCoordLaplacian φ y :=
    brownianHeat_generator_apply sigma f hφ hc y
  rw [hg]
  rfl

end SpontaneousStochasticity.Brown
