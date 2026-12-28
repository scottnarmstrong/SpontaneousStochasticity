module

public import SpontaneousStochasticity.Gaussian.Noise.Coordinates
public import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Logic.Equiv.List
import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.Order.Filter.AtTopBot.CountablyGenerated

/-!
# The isonormal map and its marginal laws

A Hilbert basis sends test vectors to square-summable coefficients. The orthonormal Gaussian
coordinates then embed these coefficients into the sample space's `L²`. On a countable basis,
convergence in `L²` gives convergence in distribution and determines the Gaussian marginal law.

Ported from RegularityStructures@280380b2cd1323a557c76c2b7483bd234ff4b651: RegularityStructures/Probability/Isonormal.lean
Ported from RegularityStructures@280380b2cd1323a557c76c2b7483bd234ff4b651: RegularityStructures/Probability/WhiteNoiseExists.lean
-/

public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal InnerProductSpace Topology

namespace SpontaneousStochasticity.Gaussian

variable {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  (b : HilbertBasis ι ℝ H)

/-- The isonormal linear isometry associated to the basis `b`. -/
@[expose] noncomputable def isonormalL2 : H →ₗᵢ[ℝ] Lp ℝ 2 (noiseLaw ι) :=
  orthonormal_noiseCoordinateLp.orthogonalFamily.linearIsometry.comp b.repr.toLinearIsometry

/-- The measurable representative chosen by `Lp` for the isonormal variable at `h`. -/
@[expose] noncomputable def isonormalValue (h : H) : (ι → ℝ) → ℝ :=
  isonormalL2 b h

theorem measurable_isonormalValue (h : H) : Measurable (isonormalValue b h) :=
  AEEqFun.measurable (isonormalL2 b h).1

theorem isonormalValue_ae (h : H) :
    isonormalValue b h =ᵐ[noiseLaw ι] isonormalL2 b h :=
  Filter.EventuallyEq.rfl

theorem memLp_isonormalValue (h : H) : MemLp (isonormalValue b h) 2 (noiseLaw ι) :=
  Lp.memLp (isonormalL2 b h)

/-- The finite sums with basis coefficients converge in `L²` along the finite subsets. -/
theorem tendsto_partialSum_isonormal (h : H) :
    Tendsto (fun s : Finset ι ↦ noiseSumLp s (fun i ↦ ⟪b i, h⟫_ℝ))
      atTop (𝓝 (isonormalL2 b h)) := by
  change Tendsto _ atTop
    (𝓝 (orthonormal_noiseCoordinateLp.orthogonalFamily.linearIsometry (b.repr h)))
  simpa only [HilbertBasis.repr_apply_apply, LinearIsometry.toSpanSingleton_apply,
    HasSum, SummationFilter.unconditional_filter, noiseSumLp] using
      orthonormal_noiseCoordinateLp.orthogonalFamily.hasSum_linearIsometry (b.repr h)

private theorem continuous_charFun_gaussianReal_zero (t : ℝ) :
    Continuous (fun v : ℝ ↦ charFun (gaussianReal 0 v.toNNReal) t) := by
  simp only [charFun_gaussianReal, Complex.ofReal_zero, mul_zero]
  fun_prop

/-- The scalar isonormal variable has the centred Gaussian law of variance `‖h‖²`. -/
theorem map_isonormalValue_eq_gaussianReal [Countable ι] (h : H) :
    (noiseLaw ι).map (isonormalValue b h) = gaussianReal 0 (‖h‖ ^ 2).toNNReal := by
  let μ := noiseLaw ι
  let X := isonormalL2 b h
  let Xs := fun s : Finset ι ↦ noiseSumLp s (fun i ↦ ⟪b i, h⟫_ℝ)
  have hLp : Tendsto Xs atTop (𝓝 X) := tendsto_partialSum_isonormal b h
  have hInMeasure : TendstoInMeasure μ (fun s ↦ ⇑(Xs s)) atTop X :=
    tendstoInMeasure_of_tendsto_Lp (p := (2 : ℝ≥0∞)) hLp
  have hDist : TendstoInDistribution (fun s ↦ ⇑(Xs s)) atTop (⇑X) (fun _ ↦ μ) μ :=
    hInMeasure.tendstoInDistribution fun s ↦ (Lp.aestronglyMeasurable (Xs s)).aemeasurable
  refine Measure.ext_of_charFun (funext fun t ↦ ?_)
  have hWeak := (ProbabilityMeasure.tendsto_iff_forall_integral_rclike_tendsto
    (Ω := ℝ) ℂ).mp hDist.tendsto
  have hChar :
      Tendsto (fun s ↦ charFun (μ.map (Xs s)) t) atTop (𝓝 (charFun (μ.map X) t)) := by
    simpa only [charFun_eq_integral_innerProbChar, ProbabilityMeasure.coe_mk] using
      hWeak (BoundedContinuousFunction.innerProbChar t)
  have hVar : Tendsto (fun s ↦ ‖Xs s‖ ^ 2) atTop (𝓝 (‖h‖ ^ 2)) := by
    simpa only [X, LinearIsometry.norm_map] using hLp.norm.pow 2
  have hGaussian :
      Tendsto (fun s ↦ charFun (μ.map (Xs s)) t) atTop
        (𝓝 (charFun (gaussianReal 0 (‖h‖ ^ 2).toNNReal) t)) := by
    simpa only [Xs, μ, map_noiseSumLp_eq_gaussianReal, Function.comp_def] using
      ((continuous_charFun_gaussianReal_zero t).tendsto _).comp hVar
  exact tendsto_nhds_unique hChar hGaussian

/-- The representative is centred. -/
theorem integral_isonormalValue [Countable ι] (h : H) :
    ∫ ω, isonormalValue b h ω ∂noiseLaw ι = 0 := by
  have hlaw : HasLaw (isonormalValue b h) (gaussianReal 0 (‖h‖ ^ 2).toNNReal) (noiseLaw ι) :=
    ⟨(measurable_isonormalValue b h).aemeasurable, map_isonormalValue_eq_gaussianReal b h⟩
  exact hlaw.integral_eq.trans integral_id_gaussianReal

/-- The second cross moment of two isonormal variables is their test-vector inner product. -/
theorem integral_mul_isonormalValue (f g : H) :
    ∫ ω, isonormalValue b f ω * isonormalValue b g ω ∂noiseLaw ι = ⟪f, g⟫_ℝ := by
  rw [← (isonormalL2 b).inner_map_map f g, MeasureTheory.L2.inner_def]
  apply integral_congr_ae
  filter_upwards with ω
  rw [Real.inner_apply]
  rfl

end SpontaneousStochasticity.Gaussian
