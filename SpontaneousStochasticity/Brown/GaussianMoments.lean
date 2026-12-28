module

public import SpontaneousStochasticity.Brown.Path
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Probability.Independence.Integration

/-!
# Moments for the Gaussian generator calculation

The standard coordinate Gaussian integrates linear tests to zero and
quadratic tests to the trace of their bilinear form.
-/

public section

namespace SpontaneousStochasticity.Brown

open Homogenization MeasureTheory ProbabilityTheory WithLp
open scoped ENNReal NNReal

variable {d : ℕ}

local notation "μG" => Measure.pi (fun _ : Fin d => gaussianReal 0 1)

/-- The standard coordinate Gaussian has all finite norm moments. -/
theorem brownianGaussian_memLp_id (p : ℝ≥0∞) (hp : p ≠ ∞) :
    MemLp (id : Vec d → Vec d) p μG := by
  let L : EuclideanSpace ℝ (Fin d) →L[ℝ] Vec d :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d => ℝ)).toContinuousLinearMap
  have hm : (stdGaussian (EuclideanSpace ℝ (Fin d))).map L = μG := by
    rw [← map_pi_eq_stdGaussian, Measure.map_map L.continuous.measurable
      (PiLp.continuous_toLp 2 _).measurable]
    change Measure.map id μG = μG
    exact Measure.map_id
  rw [← hm]
  exact (memLp_map_measure_iff aestronglyMeasurable_id L.continuous.measurable.aemeasurable).2
    ((IsGaussian.memLp_id _ p hp).continuousLinearMap_comp L)

private theorem brownianGaussian_measurePreserving_eval (i : Fin d) :
    MeasurePreserving (Function.eval i : Vec d → ℝ) μG (gaussianReal 0 1) := by
  refine ⟨measurable_pi_apply i, ?_⟩
  rw [Measure.pi_map_eval]
  simp only [measure_univ, Finset.prod_const_one, one_smul]

private theorem brownianGaussian_integral_coord (i : Fin d) :
    ∫ z : Vec d, z i ∂μG = 0 := by
  have hm := brownianGaussian_measurePreserving_eval i
  calc
    _ = ∫ y : ℝ, y ∂gaussianReal 0 1 :=
      (integral_map (f := fun y : ℝ => y) hm.measurable.aemeasurable
        continuous_id.aestronglyMeasurable).symm.trans
          (congrArg (fun m : Measure ℝ => ∫ y : ℝ, y ∂m) hm.map_eq)
    _ = _ := integral_id_gaussianReal

/-- Every linear functional has mean zero under the standard Gaussian. -/
theorem brownianGaussian_integral_linear (L : Vec d →L[ℝ] ℝ) :
    ∫ z : Vec d, L z ∂μG = 0 := by
  have hI : Integrable (id : Vec d → Vec d) μG :=
    (brownianGaussian_memLp_id 1 (by simp)).integrable (by simp)
  have he : (∫ z : Vec d, z ∂μG) = 0 := by
    ext i
    let l := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d => ℝ) i
    change l (∫ z : Vec d, z ∂μG) = 0
    exact (l.integral_comp_comm (show Integrable (fun z : Vec d => z) μG from hI)).symm.trans
      (brownianGaussian_integral_coord i)
  rw [L.integral_comp_id_comm hI, he, map_zero]

private theorem brownianGaussian_coord_memLp_two (i : Fin d) :
    MemLp (fun z : Vec d => z i) 2 μG :=
  IsGaussian.memLp_two_id.comp_measurePreserving (brownianGaussian_measurePreserving_eval i)

private theorem brownianGaussian_integral_coord_mul (i j : Fin d) :
    ∫ z : Vec d, z i * z j ∂μG = if i = j then 1 else 0 := by
  split_ifs with hij
  · subst j
    have hm := brownianGaussian_measurePreserving_eval i
    have hvar : Var[fun z : ℝ => z; gaussianReal 0 1] = ((1 : ℝ≥0) : ℝ) :=
      variance_fun_id_gaussianReal
    rw [variance_eq_integral (by fun_prop), integral_id_gaussianReal] at hvar
    calc
      _ = ∫ z : ℝ, z ^ 2 ∂gaussianReal 0 1 := by
        have hsq : AEStronglyMeasurable (fun z : ℝ => z ^ 2) (gaussianReal 0 1) :=
          (continuous_id.pow 2).aestronglyMeasurable
        have he := (integral_map (f := fun z : ℝ => z ^ 2) hm.measurable.aemeasurable
          (hm.map_eq.symm ▸ hsq)).symm.trans
            (congrArg (fun m : Measure ℝ => ∫ y : ℝ, y ^ 2 ∂m) hm.map_eq)
        simpa only [Function.eval, pow_two] using he
      _ = _ := by simpa using hvar
  · have hI := iIndepFun_pi (μ := fun _ : Fin d => gaussianReal 0 1)
      (X := fun _ => (id : ℝ → ℝ)) (fun _ => aemeasurable_id)
    have h := hI.indepFun hij
    change IndepFun (fun z : Vec d => z i) (fun z : Vec d => z j) μG at h
    rw [h.integral_fun_mul_eq_mul_integral ((measurable_pi_apply i).aestronglyMeasurable)
      ((measurable_pi_apply j).aestronglyMeasurable),
      brownianGaussian_integral_coord i, zero_mul]

private theorem brownian_sum_basisVec (x : Vec d) :
    (∑ i : Fin d, x i • basisVec i) = x := by
  ext j
  simp [basisVec, Finset.sum_apply, Pi.single_apply, mul_ite]

/-- The expected value of a quadratic test is the trace in the shell coordinates. -/
theorem brownianGaussian_integral_bilinear (B : Vec d →L[ℝ] Vec d →L[ℝ] ℝ) :
    ∫ z : Vec d, B z z ∂μG = ∑ i : Fin d, B (basisVec i) (basisVec i) := by
  have hExpand (z : Vec d) :
      B z z = ∑ i : Fin d, ∑ j : Fin d, B (basisVec j) (basisVec i) * (z i * z j) := by
    conv_lhs => rw [← brownian_sum_basisVec z]
    simp only [map_sum, map_smul, sum_apply, smul_apply,
      smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have hI (i j : Fin d) : Integrable
      (fun z : Vec d => B (basisVec j) (basisVec i) * (z i * z j)) μG :=
    ((brownianGaussian_coord_memLp_two i).integrable_mul
      (brownianGaussian_coord_memLp_two j)).const_mul _
  have hEq : (∫ z : Vec d, B z z ∂μG) =
      ∫ z : Vec d, ∑ i : Fin d, ∑ j : Fin d,
        B (basisVec j) (basisVec i) * (z i * z j) ∂μG :=
    integral_congr_ae (Filter.Eventually.of_forall hExpand)
  rw [hEq]
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ fun j _ => hI i j)]
  simp_rw [integral_finsetSum _ (fun j _ => hI _ j), integral_const_mul,
    brownianGaussian_integral_coord_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [mul_ite]

end SpontaneousStochasticity.Brown
