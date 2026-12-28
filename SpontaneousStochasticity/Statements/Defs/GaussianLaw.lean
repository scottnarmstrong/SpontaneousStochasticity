module

public import Homogenization.Ambient.Euclidean
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

/-! # Gaussian probability laws in the shell coordinates -/

public section

set_option autoImplicit false

namespace SpontaneousStochasticity

open Homogenization MeasureTheory ProbabilityTheory

/-- The Gaussian with mean `a` and positive semidefinite covariance `S`,
including singular covariances. -/
@[expose] noncomputable def gaussianLaw {d : ℕ} (a : Vec d)
    (S : Mat d) (_hS : S.PosSemidef) : ProbabilityMeasure (Vec d) := by
  let mu := multivariateGaussian (HilbertVec.ofVec a) S
  have hf : Continuous (HilbertVec.toVec : HilbertVec d → Vec d) :=
    PiLp.continuous_ofLp _ _
  exact ⟨mu.map HilbertVec.toVec,
    (Measure.isProbabilityMeasure_map_iff hf.measurable.aemeasurable).2 inferInstance⟩

end SpontaneousStochasticity
