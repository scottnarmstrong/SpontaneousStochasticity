module

public import SpontaneousStochasticity.Statements.Defs.Gaussian.IsGaussianZeroShellLaw
public import SpontaneousStochasticity.Gaussian.Field.Construction
import SpontaneousStochasticity.Gaussian.Field.Identification
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic

/-! # Gaussian characterization of the white-noise realization -/

public section

namespace SpontaneousStochasticity.Gaussian

open Algsuperdiff.Frozen.Assumptions Homogenization MeasureTheory ProbabilityTheory
open scoped InnerProductSpace

/-- Translating and reflecting both tests gives the autocorrelation at the displacement
from the first evaluation point to the second. -/
theorem inner_profileTranslateLp_eq_profileAutocorr {d : ℕ} {psi : Vec d → ℝ}
    (hpsi : IsShellProfile d psi) (x y : Vec d) :
    ⟪profileTranslateLp hpsi x, profileTranslateLp hpsi y⟫_ℝ =
      profileAutocorr psi (y - x) := by
  rw [L2.inner_def]
  calc
    _ = ∫ u, psi (x - u) * psi (y - u) := by
      apply integral_congr_ae
      filter_upwards [profileTranslateLp_coeFn hpsi x, profileTranslateLp_coeFn hpsi y]
        with u hx hy
      change profileTranslateLp hpsi y u * profileTranslateLp hpsi x u = _
      rw [hx, hy, mul_comm]
    _ = ∫ u, psi (x - u) * psi ((x - u) + (y - x)) := by
      congr 1
      funext u
      rw [show (x - u) + (y - x) = y - u by abel]
    _ = profileAutocorr psi (y - x) :=
      (volume.measurePreserving_sub_left x).integral_comp (measurableEmbedding_subLeft x)
        (fun u => psi u * psi (u + (y - x)))

/-- The probability law of the constructed field has jointly Gaussian scalar
evaluations with the prescribed means and covariances. -/
theorem isGaussianZeroShellLaw_map_field {d : ℕ} {psi : Vec d → ℝ}
    (hpsi : IsShellProfile d psi) (a : ℝ) :
    IsGaussianZeroShellLaw d a psi
      (ProbabilityMeasure.map
        (⟨noiseLaw (GaussianNoiseIndex d), inferInstance⟩ : ProbabilityMeasure _)
        (gaussianZeroShellField d a psi)) := by
  let field := gaussianZeroShellField d a psi
  have hf : Measurable field := measurable_gaussianZeroShellField d a psi
  have hgaussian : IsGaussianProcess
      (fun (p : Vec d × Fin d × Fin d) ω => field ω p.1 p.2.1 p.2.2)
      (noiseLaw (GaussianNoiseIndex d)) :=
    ((isGaussianProcess_matrixNoiseValue
      (fun (p : Vec d × Fin d × Fin d) => p.2.1) (fun p => p.2.2)
      (fun p => profileTranslateLp hpsi p.1)).smul (fun _ => a)).congr
        (fun p => (gaussianZeroShellField_apply_ae hpsi a p.1 p.2.1 p.2.2).symm)
  constructor
  · constructor
    intro I
    have hI : Measurable (fun (j : ShellField d) (p : I) => j p.1.1 p.1.2.1 p.1.2.2) :=
      Measurable.of_eval fun p => ShellField.measurable_eval_entry p.1.1 p.1.2.1 p.1.2.2
    refine ⟨hI.aemeasurable, ?_⟩
    change IsGaussian ((Measure.map field (noiseLaw (GaussianNoiseIndex d))).map
      (fun (j : ShellField d) (p : I) => j p.1.1 p.1.2.1 p.1.2.2))
    rw [Measure.map_map hI hf]
    exact (hgaussian.hasGaussianLaw I).isGaussian_map
  · intro x i k
    change (∫ j, j x i k ∂Measure.map field (noiseLaw (GaussianNoiseIndex d))) = 0
    rw [integral_map hf.aemeasurable (ShellField.measurable_eval_entry x i k).aestronglyMeasurable]
    rw [integral_congr_ae (gaussianZeroShellField_apply_ae hpsi a x i k), integral_const_mul,
      integral_matrixNoiseValue, mul_zero]
  · intro x y i k l m
    have hxy : Measurable (fun j : ShellField d => j x i k * j y l m) :=
      (ShellField.measurable_eval_entry x i k).mul (ShellField.measurable_eval_entry y l m)
    change (∫ j, j x i k * j y l m ∂Measure.map field (noiseLaw (GaussianNoiseIndex d))) = _
    rw [integral_map hf.aemeasurable hxy.aestronglyMeasurable]
    have hproduct : (fun ω => field ω x i k * field ω y l m)
        =ᵐ[noiseLaw (GaussianNoiseIndex d)] fun ω =>
          (a * matrixNoiseValue i k (profileTranslateLp hpsi x) ω) *
            (a * matrixNoiseValue l m (profileTranslateLp hpsi y) ω) :=
      (gaussianZeroShellField_apply_ae hpsi a x i k).mul
        (gaussianZeroShellField_apply_ae hpsi a y l m)
    rw [integral_congr_ae hproduct]
    simp_rw [mul_mul_mul_comm a _ a, ← sq a, integral_const_mul, integral_mul_matrixNoiseValue,
      inner_profileTranslateLp_eq_profileAutocorr]
    ring

end SpontaneousStochasticity.Gaussian
