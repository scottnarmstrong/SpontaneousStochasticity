module

public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.ProductMeasure
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.Basic
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
import Mathlib.Probability.Independence.InfinitePi

/-!
# Product Gaussian coordinates

The standard coordinate variables form an orthonormal family in the probability space's
`L²`. Finite linear combinations have centred Gaussian laws.

Ported from RegularityStructures@280380b2cd1323a557c76c2b7483bd234ff4b651: RegularityStructures/Probability/GaussianSequence.lean
Ported from RegularityStructures@280380b2cd1323a557c76c2b7483bd234ff4b651: RegularityStructures/Probability/Isonormal.lean
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal InnerProductSpace ProbabilityTheory

namespace SpontaneousStochasticity.Gaussian

/-- The probability law of independent standard normal coordinates. -/
@[expose] noncomputable def noiseLaw (ι : Type*) : Measure (ι → ℝ) :=
  Measure.infinitePi (fun _ : ι ↦ gaussianReal 0 1)

instance instIsProbabilityMeasure_noiseLaw (ι : Type*) : IsProbabilityMeasure (noiseLaw ι) := by
  unfold noiseLaw
  infer_instance

variable {ι : Type*}

private theorem noiseCoordinate_hasLaw (i : ι) :
    HasLaw (fun ω : ι → ℝ ↦ ω i) (gaussianReal 0 1) (noiseLaw ι) :=
  (measurePreserving_eval_infinitePi (fun _ : ι ↦ gaussianReal 0 1) i).hasLaw

private theorem memLp_noiseCoordinate (i : ι) : MemLp (fun ω ↦ ω i) 2 (noiseLaw ι) :=
  (noiseCoordinate_hasLaw i).memLp (memLp_id_gaussianReal' 2 ENNReal.ofNat_ne_top)

private theorem integral_noiseCoordinate (i : ι) : ∫ ω, ω i ∂noiseLaw ι = 0 :=
  (noiseCoordinate_hasLaw i).integral_eq.trans integral_id_gaussianReal

private theorem iIndepFun_noiseCoordinate :
    iIndepFun (fun (i : ι) (ω : ι → ℝ) ↦ ω i) (noiseLaw ι) := by
  unfold noiseLaw
  exact iIndepFun_infinitePi (X := fun _ ↦ id) (fun _ ↦ measurable_id)

/-- The coordinate variable as an element of `L²`. -/
noncomputable def noiseCoordinateLp (i : ι) : Lp ℝ 2 (noiseLaw ι) :=
  (memLp_noiseCoordinate i).toLp (fun ω ↦ ω i)

private theorem noiseCoordinateLp_ae (i : ι) :
    (noiseCoordinateLp i : (ι → ℝ) → ℝ) =ᵐ[noiseLaw ι] fun ω ↦ ω i :=
  (memLp_noiseCoordinate i).coeFn_toLp

private theorem inner_noiseCoordinateLp_eq_covariance (i j : ι) :
    ⟪noiseCoordinateLp i, noiseCoordinateLp j⟫_ℝ =
      cov[fun ω ↦ ω i, fun ω ↦ ω j; noiseLaw ι] := by
  rw [covariance_eq_sub (memLp_noiseCoordinate i) (memLp_noiseCoordinate j),
    integral_noiseCoordinate i, zero_mul, sub_zero, MeasureTheory.L2.inner_def]
  apply integral_congr_ae
  filter_upwards [noiseCoordinateLp_ae i, noiseCoordinateLp_ae j] with ω hi hj
  rw [Real.inner_apply, hi, hj]
  rfl

/-- The Gaussian coordinate variables are orthonormal in `L²`. -/
theorem orthonormal_noiseCoordinateLp : Orthonormal ℝ (noiseCoordinateLp (ι := ι)) := by
  classical
  rw [orthonormal_iff_ite]
  intro i j
  rw [inner_noiseCoordinateLp_eq_covariance]
  by_cases hij : i = j
  · subst j
    rw [ite_eq_left rfl, covariance_self (noiseCoordinate_hasLaw i).aemeasurable,
      (noiseCoordinate_hasLaw i).variance_eq, variance_id_gaussianReal, NNReal.coe_one]
  · rw [ite_eq_right hij]
    exact (iIndepFun_noiseCoordinate.indepFun hij).covariance_eq_zero
      (memLp_noiseCoordinate i) (memLp_noiseCoordinate j)

/-- The finite linear combination of Gaussian coordinates as an `L²` element. -/
@[expose] noncomputable def noiseSumLp (s : Finset ι) (a : ι → ℝ) : Lp ℝ 2 (noiseLaw ι) :=
  ∑ i ∈ s, a i • noiseCoordinateLp i

/-- The `L²` sum agrees almost everywhere with the pointwise coordinate sum. -/
theorem noiseSumLp_ae (s : Finset ι) (a : ι → ℝ) :
    (noiseSumLp s a : (ι → ℝ) → ℝ) =ᵐ[noiseLaw ι] fun ω ↦ ∑ i ∈ s, a i * ω i := by
  refine (Lp.coeFn_fun_finsetSum s (fun i ↦ a i • noiseCoordinateLp i)).trans ?_
  have hterm (i : ι) :
      ((a i • noiseCoordinateLp i : Lp ℝ 2 (noiseLaw ι)) : (ι → ℝ) → ℝ)
        =ᵐ[noiseLaw ι] fun ω ↦ a i * ω i := by
    filter_upwards [Lp.coeFn_smul (a i) (noiseCoordinateLp i), noiseCoordinateLp_ae i]
      with ω hsmul hi
    rw [hsmul]
    simp only [Pi.smul_apply, smul_eq_mul, hi]
  filter_upwards [eventuallyEq_sum (s := s) fun i _ ↦ hterm i] with ω hω
  simpa only [Finset.sum_apply] using hω

private theorem hasGaussianLaw_noiseSumLp (s : Finset ι) (a : ι → ℝ) :
    HasGaussianLaw (noiseSumLp s a : (ι → ℝ) → ℝ) (noiseLaw ι) := by
  classical
  have h := (iIndepFun_noiseCoordinate.precomp (g := Subtype.val (p := (· ∈ s)))
    Subtype.val_injective).comp (fun i x ↦ a i * x) (fun _ ↦ by fun_prop)
  have hsum : HasGaussianLaw (fun ω : ι → ℝ ↦ ∑ i : s, a i * ω i) (noiseLaw ι) :=
    h.hasGaussianLaw_fun_sum fun i ↦
      (noiseCoordinate_hasLaw (i : ι)).hasGaussianLaw.fun_smul (a i)
  apply hsum.congr
  filter_upwards [noiseSumLp_ae s a] with ω hω
  rw [Finset.sum_coe_sort s (fun i ↦ a i * ω i), hω]

private theorem integral_noiseSumLp (s : Finset ι) (a : ι → ℝ) :
    ∫ ω, noiseSumLp s a ω ∂noiseLaw ι = 0 := by
  rw [integral_congr_ae (noiseSumLp_ae s a), integral_finsetSum]
  · simp only [integral_const_mul, integral_noiseCoordinate, mul_zero, Finset.sum_const_zero]
  · exact fun i _ ↦ ((memLp_noiseCoordinate i).integrable one_le_two).const_mul (a i)

/-- The finite sum is centred Gaussian with variance equal to its squared `L²` norm. -/
theorem map_noiseSumLp_eq_gaussianReal (s : Finset ι) (a : ι → ℝ) :
    (noiseLaw ι).map (noiseSumLp s a) = gaussianReal 0 (‖noiseSumLp s a‖ ^ 2).toNNReal := by
  let X := noiseSumLp s a
  have hmean := integral_noiseSumLp s a
  have hvar : Var[(X : (ι → ℝ) → ℝ); noiseLaw ι] = ‖X‖ ^ 2 := by
    rw [variance_of_integral_eq_zero (Lp.aestronglyMeasurable X).aemeasurable hmean,
      ← real_inner_self_eq_norm_sq, MeasureTheory.L2.inner_def]
    apply integral_congr_ae
    filter_upwards with ω
    rw [Real.inner_apply, pow_two]
  rw [(hasGaussianLaw_noiseSumLp s a).map_eq_gaussianReal, hmean, hvar]

end SpontaneousStochasticity.Gaussian
