module

public import Algsuperdiff.Frozen.Assumptions.ShellLawJ3
public import SpontaneousStochasticity.Statements.Defs.Gaussian.GaussianShellLaw
public import SpontaneousStochasticity.Statements.Defs.Gaussian.IsShellProfile
import SpontaneousStochasticity.Gaussian.Law.Characterization
import SpontaneousStochasticity.Gaussian.Profile.Autocorr
import SpontaneousStochasticity.Gaussian.Sequence.Law
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic

/-!
# Symmetries of the Gaussian shell law

Signed-permutation conjugation and negation preserve the Gaussian
characterization of the zero shell. Triadic scaling commutes with both
actions, so the symmetries extend to the law of the whole sequence.
-/

public section

namespace SpontaneousStochasticity.Gaussian

open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Frozen.Assumptions.ShellField
open Homogenization MeasureTheory ProbabilityTheory

variable {d : ℕ} {a : ℝ} {psi : Vec d → ℝ} {mu : ProbabilityMeasure (ShellField d)}

private theorem gaussianZeroShellLaw_characterization (hpsi : IsShellProfile d psi) (a : ℝ) :
    IsGaussianZeroShellLaw d a psi (gaussianZeroShellLaw d a psi) := by
  rw [gaussianZeroShellLaw_eq_map hpsi a]
  exact isGaussianZeroShellLaw_map_field hpsi a

private theorem isGaussianProcess_eval_map {A : ShellField d → ShellField d}
    (hA : Measurable A)
    (h : IsGaussianProcess
      (fun (p : Vec d × Fin d × Fin d) j => A j p.1 p.2.1 p.2.2) mu.toMeasure) :
    IsGaussianProcess
      (fun (p : Vec d × Fin d × Fin d) (j : ShellField d) => j p.1 p.2.1 p.2.2)
      (mu.map A).toMeasure := by
  constructor
  intro I
  let eval : ShellField d → I → ℝ := fun j p => j p.1.1 p.1.2.1 p.1.2.2
  have heval : Measurable eval := Measurable.of_eval fun p =>
    measurable_eval_entry p.1.1 p.1.2.1 p.1.2.2
  refine ⟨heval.aemeasurable, ?_⟩
  change IsGaussian (((mu.map A).toMeasure).map eval)
  rw [ProbabilityMeasure.toMeasure_map, Measure.map_map heval hA]
  exact (h.hasGaussianLaw I).isGaussian_map

private theorem rotate_entry_signedPerm (R : Mat d) (hR : IsSignedPermutationMatrix R)
    (σ : Equiv.Perm (Fin d)) (s : Fin d → ℝ)
    (hcol : ∀ p i, R p i = if p = σ i then s i else 0)
    (j : ShellField d) (x : Vec d) (i k : Fin d) :
    rotate R hR j x i k = (s i * s k) * j (matVecMul R x) (σ i) (σ k) := by
  rw [rotate_apply, Matrix.mul_apply]
  simp_rw [Matrix.mul_apply, matTranspose, Matrix.transpose_apply, hcol,
    ite_mul, mul_ite, zero_mul, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  ring

private theorem signedPerm_column_sq (R : Mat d) (hR : IsSignedPermutationMatrix R)
    (σ : Equiv.Perm (Fin d)) (s : Fin d → ℝ)
    (hcol : ∀ p i, R p i = if p = σ i then s i else 0)
    (i : Fin d) : s i * s i = 1 := by
  have h := congrArg (fun M : Mat d => M i i) hR.transpose_mul_self
  change (matTranspose R * R) i i = (1 : Mat d) i i at h
  simpa only [Matrix.mul_apply, matTranspose, Matrix.transpose_apply, hcol,
    ite_mul, mul_ite, zero_mul, mul_zero, ite_self, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true, Matrix.one_apply_eq] using h

private theorem signedPerm_covariance_delta (σ : Equiv.Perm (Fin d)) (s : Fin d → ℝ)
    (hs : ∀ i, s i * s i = 1) (i k l m : Fin d) :
    (s i * s k) * (s l * s m) * (if σ i = σ l ∧ σ k = σ m then 1 else 0) =
      if i = l ∧ k = m then 1 else 0 := by
  simp only [Equiv.apply_eq_iff_eq]
  split
  · next h =>
      obtain ⟨rfl, rfl⟩ := h
      rw [mul_one, mul_mul_mul_comm, hs, hs, mul_one]
  · rw [mul_zero]

private theorem isGaussianZeroShellLaw_map_rotate (hpsi : IsShellProfile d psi)
    (hmu : IsGaussianZeroShellLaw d a psi mu) (R : Mat d) (hR : IsSignedPermutationMatrix R) :
    IsGaussianZeroShellLaw d a psi (mu.map (rotate R hR)) := by
  have hperm := hR
  obtain ⟨σ, s, _, hcol⟩ := hperm
  have hentry := rotate_entry_signedPerm R hR σ s hcol
  have hA := measurable_rotate R hR
  constructor
  · apply isGaussianProcess_eval_map hA
    have hg := (hmu.gaussian.comp_right (fun p : Vec d × Fin d × Fin d =>
      (matVecMul R p.1, σ p.2.1, σ p.2.2))).smul (fun p => s p.2.1 * s p.2.2)
    exact hg.congr fun p => Filter.Eventually.of_forall fun j => (hentry j p.1 p.2.1 p.2.2).symm
  · intro x i k
    rw [ProbabilityMeasure.toMeasure_map,
      integral_map hA.aemeasurable (measurable_eval_entry x i k).aestronglyMeasurable]
    simp_rw [hentry]
    rw [integral_const_mul, hmu.mean_zero, mul_zero]
  · intro x y i k l m
    have he : Measurable (fun (j : ShellField d) => j x i k * j y l m) :=
      (measurable_eval_entry x i k).mul (measurable_eval_entry y l m)
    have hdisp : matVecMul R y - matVecMul R x = matVecMul R (y - x) := by
      exact (Matrix.mulVec_sub R y x).symm
    rw [ProbabilityMeasure.toMeasure_map, integral_map hA.aemeasurable he.aestronglyMeasurable]
    simp_rw [hentry, mul_mul_mul_comm (s i * s k) _ (s l * s m)]
    rw [integral_const_mul, hmu.covariance, hdisp, profileAutocorr_signedPerm hpsi hR]
    have hs := signedPerm_column_sq R hR σ s hcol
    have hcross := signedPerm_covariance_delta σ s hs i k l m
    have hswap := signedPerm_covariance_delta σ s hs i k m l
    rw [mul_comm (s m) (s l)] at hswap
    calc
      _ = a ^ 2 * profileAutocorr psi (y - x) *
          (((s i * s k) * (s l * s m) * (if σ i = σ l ∧ σ k = σ m then 1 else 0)) -
            ((s i * s k) * (s l * s m) * (if σ i = σ m ∧ σ k = σ l then 1 else 0))) := by ring
      _ = _ := by rw [hcross, hswap]

private theorem isGaussianZeroShellLaw_map_negate (hmu : IsGaussianZeroShellLaw d a psi mu) :
    IsGaussianZeroShellLaw d a psi (mu.map negate) := by
  constructor
  · apply isGaussianProcess_eval_map measurable_negate
    exact (hmu.gaussian.smul (fun _ => -1)).congr fun p =>
      Filter.Eventually.of_forall fun j => by
        change (-1 : ℝ) • j p.1 p.2.1 p.2.2 = negate j p.1 p.2.1 p.2.2
        rw [negate_apply, Matrix.neg_apply, neg_one_smul]
  · intro x i k
    rw [ProbabilityMeasure.toMeasure_map, integral_map measurable_negate.aemeasurable
      (measurable_eval_entry x i k).aestronglyMeasurable]
    simp_rw [negate_apply, Matrix.neg_apply, integral_neg, hmu.mean_zero, neg_zero]
  · intro x y i k l m
    have he : Measurable (fun (j : ShellField d) => j x i k * j y l m) :=
      (measurable_eval_entry x i k).mul (measurable_eval_entry y l m)
    rw [ProbabilityMeasure.toMeasure_map, integral_map measurable_negate.aemeasurable
      he.aestronglyMeasurable]
    simpa only [negate_apply, Matrix.neg_apply, neg_mul_neg] using hmu.covariance x y i k l m

/-- The Gaussian zero-shell law is invariant under signed-permutation conjugation. -/
theorem map_rotate_gaussianZeroShellLaw (hpsi : IsShellProfile d psi) (a : ℝ)
    (R : Mat d) (hR : IsSignedPermutationMatrix R) :
    (gaussianZeroShellLaw d a psi).map (rotate R hR) = gaussianZeroShellLaw d a psi := by
  have h := gaussianZeroShellLaw_characterization hpsi a
  exact isGaussianZeroShellLaw_unique (isGaussianZeroShellLaw_map_rotate hpsi h R hR) h

/-- The Gaussian zero-shell law is invariant under negation. -/
theorem map_negate_gaussianZeroShellLaw (hpsi : IsShellProfile d psi) (a : ℝ) :
    (gaussianZeroShellLaw d a psi).map negate = gaussianZeroShellLaw d a psi := by
  have h := gaussianZeroShellLaw_characterization hpsi a
  exact isGaussianZeroShellLaw_unique (isGaussianZeroShellLaw_map_negate h) h

/-- The Gaussian shell sequence satisfies both symmetries in (J3). -/
theorem shellLawJ3_gaussianShellLaw (hpsi : IsShellProfile d psi) (a gamma : ℝ) :
    ShellLawJ3 d (gaussianShellLaw d gamma a psi) := by
  constructor
  · intro R hR
    exact map_rotateSequence_shellSequenceLawOf gamma (gaussianZeroShellLaw d a psi) R hR
      (map_rotate_gaussianZeroShellLaw hpsi a R hR)
  · exact map_negateSequence_shellSequenceLawOf gamma (gaussianZeroShellLaw d a psi)
      (map_negate_gaussianZeroShellLaw hpsi a)

end SpontaneousStochasticity.Gaussian
