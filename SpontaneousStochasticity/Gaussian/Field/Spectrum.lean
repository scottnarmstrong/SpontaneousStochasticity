module

public import SpontaneousStochasticity.Gaussian.Field.MatrixNoise
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Order.Filter.AtTopBot.Finset

/-! # Finite matrix-noise tests and convergence in measure -/

public section

namespace SpontaneousStochasticity.Gaussian

open Filter MeasureTheory
open scoped ENNReal InnerProductSpace Pointwise Topology

variable {d : ℕ}

private noncomputable def gaussianMatrixPrefix (s : Finset (gaussianBasisIndex d)) :
    Finset (GaussianNoiseIndex d) :=
  Finset.univ ×ˢ (Finset.univ ×ˢ s)

private theorem tendsto_gaussianMatrixPrefix (d : ℕ) :
    Tendsto (gaussianMatrixPrefix (d := d)) atTop atTop := by
  apply Monotone.tendsto_atTop_finset
  · intro s t hst r hr
    exact Finset.mem_product.2 ⟨Finset.mem_univ _, Finset.mem_product.2
      ⟨Finset.mem_univ _, hst (Finset.mem_product.1 (Finset.mem_product.1 hr).2).2⟩⟩
  · intro r
    refine ⟨{r.2.2}, ?_⟩
    simp [gaussianMatrixPrefix]

/-- At a fixed noise sample the finite antisymmetrized sum is a continuous linear test. -/
noncomputable def gaussianMatrixPartialTest (a : ℝ) (i k : Fin d)
    (s : Finset (gaussianBasisIndex d)) (ω : GaussianNoiseIndex d → ℝ) :
    GaussianSpatialL2 d →L[ℝ] ℝ :=
  ∑ r ∈ s, (a / Real.sqrt 2 * (ω (i, k, r) - ω (k, i, r))) •
    innerSL ℝ (gaussianSpatialBasis d r)

theorem gaussianMatrixPartialTest_apply (a : ℝ) (i k : Fin d)
    (s : Finset (gaussianBasisIndex d)) (ω : GaussianNoiseIndex d → ℝ)
    (f : GaussianSpatialL2 d) :
    gaussianMatrixPartialTest a i k s ω f =
      ∑ r ∈ s, (a / Real.sqrt 2 * (ω (i, k, r) - ω (k, i, r))) * ⟪gaussianSpatialBasis d r, f⟫_ℝ := by
  simp only [gaussianMatrixPartialTest, sum_apply,
    smul_apply, innerSL_apply_apply, smul_eq_mul]

theorem measurable_gaussianMatrixPartialTest (a : ℝ) (i k : Fin d)
    (s : Finset (gaussianBasisIndex d)) (f : GaussianSpatialL2 d) :
    Measurable (fun ω => gaussianMatrixPartialTest a i k s ω f) := by
  simp only [gaussianMatrixPartialTest_apply]
  apply Finset.measurable_fun_sum
  intro r _
  exact (measurable_const.mul
    ((measurable_pi_apply (i, k, r)).sub (measurable_pi_apply (k, i, r)))).mul_const _

private theorem sum_gaussianNoiseEntryTest (i k : Fin d) (s : Finset (gaussianBasisIndex d))
    (ω : GaussianNoiseIndex d → ℝ) (f : GaussianSpatialL2 d) :
    ∑ r ∈ gaussianMatrixPrefix s, gaussianNoiseEntryTest i k f r * ω r =
      ∑ r ∈ s, ⟪gaussianSpatialBasis d r, f⟫_ℝ * ω (i, k, r) := by
  classical
  let c : GaussianNoiseIndex d → ℝ := fun r => gaussianNoiseEntryTest i k f r * ω r
  change (∑ r ∈ gaussianMatrixPrefix s, c r) = _
  rw [gaussianMatrixPrefix, Finset.sum_product]
  simp_rw [Finset.sum_product]
  simp only [c, gaussianNoiseEntryTest_apply]
  simp_rw [ite_and, ite_mul, zero_mul, Finset.sum_ite_irrel, Finset.sum_const_zero]
  simp

private theorem gaussianMatrixPartialTest_eq_coeffSum (a : ℝ) (i k : Fin d)
    (s : Finset (gaussianBasisIndex d)) (ω : GaussianNoiseIndex d → ℝ)
    (f : GaussianSpatialL2 d) :
    (∑ r ∈ gaussianMatrixPrefix s,
      ⟪gaussianNoiseBasis d r, a • matrixNoiseTest i k f⟫_ℝ * ω r) =
        gaussianMatrixPartialTest a i k s ω f := by
  have he (r : GaussianNoiseIndex d) :
      ⟪gaussianNoiseBasis d r, a • matrixNoiseTest i k f⟫_ℝ * ω r =
        (a / Real.sqrt 2) *
          (gaussianNoiseEntryTest i k f r * ω r - gaussianNoiseEntryTest k i f r * ω r) := by
    rw [gaussianNoiseBasis_repr]
    simp only [matrixNoiseTest, lp.coeFn_smul, lp.coeFn_sub, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
    rw [div_eq_mul_inv]
    ring
  simp_rw [he, ← Finset.mul_sum, Finset.sum_sub_distrib, sum_gaussianNoiseEntryTest,
    gaussianMatrixPartialTest_apply, mul_sub, Finset.mul_sum]
  rw [← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun r _ => by ring

/-- Finite matrix-noise tests converge in measure to the normalized isonormal evaluation. -/
theorem tendstoInMeasure_gaussianMatrixPartialTest (a : ℝ) (i k : Fin d) (f : GaussianSpatialL2 d) :
    TendstoInMeasure (noiseLaw (GaussianNoiseIndex d))
      (fun s ω => gaussianMatrixPartialTest a i k s ω f) atTop
      (fun ω => a * matrixNoiseValue i k f ω) := by
  let b := gaussianNoiseBasis d
  let h := a • matrixNoiseTest i k f
  have ht := (tendsto_partialSum_isonormal b h).comp (tendsto_gaussianMatrixPrefix d)
  refine (tendstoInMeasure_of_tendsto_Lp ht).congr (fun s => ?_) ?_
  · simpa only [Function.comp_def, b, h, gaussianMatrixPartialTest_eq_coeffSum] using
      noiseSumLp_ae (gaussianMatrixPrefix s) (fun r => ⟪b r, h⟫_ℝ)
  · rw [show h = a • matrixNoiseTest i k f from rfl, map_smul]
    exact Lp.coeFn_smul _ _

end SpontaneousStochasticity.Gaussian
