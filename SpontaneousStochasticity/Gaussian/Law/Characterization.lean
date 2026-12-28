module

public import SpontaneousStochasticity.Statements.Defs.Gaussian.GaussianZeroShellLaw
public import SpontaneousStochasticity.Gaussian.Law.Realization
import SpontaneousStochasticity.Gaussian.Law.Extensionality
import Mathlib.Probability.Distributions.Gaussian.CharFun
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic

/-! # Uniqueness and identification of the Gaussian zero-shell law -/

public section

namespace SpontaneousStochasticity.Gaussian

open Algsuperdiff.Frozen.Assumptions Homogenization MeasureTheory ProbabilityTheory

private theorem finiteGaussianLaw_eq {ι : Type*} [Fintype ι]
    {mu nu : Measure (ι → ℝ)} [IsGaussian mu] [IsGaussian nu]
    (hmu : ∫ z, id z ∂mu = 0) (hnu : ∫ z, id z ∂nu = 0)
    (hcross : ∀ i k, (∫ z, z i * z k ∂mu) = ∫ z, z i * z k ∂nu) :
    mu = nu := by
  classical
  let proj (i : ι) : StrongDual ℝ (ι → ℝ) := ContinuousLinearMap.proj i
  have hexpand (L : StrongDual ℝ (ι → ℝ)) :
      L = ∑ i, L (Pi.single i 1) • proj i := by
    ext z
    calc
      L z = L (∑ i, Pi.single i (z i)) := congrArg L (Finset.univ_sum_single z).symm
      _ = (∑ i, L (Pi.single i 1) • proj i) z := by
        rw [map_sum, sum_apply]
        apply Finset.sum_congr rfl
        intro i _
        have hs : Pi.single i (z i) = z i • (Pi.single i 1 : ι → ℝ) := by
          ext k
          by_cases hik : k = i
          · subst k
            simp
          · simp [Pi.single_eq_of_ne hik, Pi.smul_apply]
        rw [hs, map_smul]
        change z i * L (Pi.single i 1) = L (Pi.single i 1) * z i
        exact mul_comm _ _
  have hproj (i k : ι) :
      covarianceBilinDual mu (proj i) (proj k) = covarianceBilinDual nu (proj i) (proj k) := by
    rw [covarianceBilinDual_apply' IsGaussian.memLp_two_id,
      covarianceBilinDual_apply' IsGaussian.memLp_two_id, hmu, hnu]
    simp only [sub_zero]
    exact hcross i k
  apply IsGaussian.ext_covarianceBilinDual (hmu.trans hnu.symm)
  ext L M
  rw [hexpand L, hexpand M]
  simp only [map_sum, sum_apply, map_smul,
    smul_apply, hproj]

private theorem integral_gaussianMarginal_eq_zero {d : ℕ} {a : ℝ} {psi : Vec d → ℝ}
    {mu : ProbabilityMeasure (ShellField d)} (hmu : IsGaussianZeroShellLaw d a psi mu)
    (I : Finset (Vec d × Fin d × Fin d)) :
    ∫ j, (fun p : I => j p.1.1 p.1.2.1 p.1.2.2) ∂mu.toMeasure = 0 := by
  have hI : Integrable (fun (j : ShellField d) (p : I) => j p.1.1 p.1.2.1 p.1.2.2)
      mu.toMeasure :=
    (hmu.gaussian.hasGaussianLaw I).integrable
  funext p
  let proj : (I → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj p
  change proj (∫ j, (fun q : I => j q.1.1 q.1.2.1 q.1.2.2) ∂mu.toMeasure) = 0
  rw [← proj.integral_comp_comm hI]
  exact hmu.mean_zero p.1.1 p.1.2.1 p.1.2.2

/-- The Gaussian characterization uniquely determines the probability law on shell fields. -/
theorem isGaussianZeroShellLaw_unique {d : ℕ} {a : ℝ} {psi : Vec d → ℝ}
    {mu nu : ProbabilityMeasure (ShellField d)}
    (hmu : IsGaussianZeroShellLaw d a psi mu) (hnu : IsGaussianZeroShellLaw d a psi nu) :
    mu = nu := by
  apply shellFieldLaw_ext_of_pointValues
  intro I
  let eval : ShellField d → I → ℝ := fun j p => j p.1.1 p.1.2.1 p.1.2.2
  have heval : Measurable eval := Measurable.of_eval fun p =>
    ShellField.measurable_eval_entry p.1.1 p.1.2.1 p.1.2.2
  change mu.toMeasure.map eval = nu.toMeasure.map eval
  have : IsGaussian (mu.toMeasure.map eval) := (hmu.gaussian.hasGaussianLaw I).isGaussian_map
  have : IsGaussian (nu.toMeasure.map eval) := (hnu.gaussian.hasGaussianLaw I).isGaussian_map
  apply finiteGaussianLaw_eq
  · rw [integral_map heval.aemeasurable continuous_id.aestronglyMeasurable]
    exact integral_gaussianMarginal_eq_zero hmu I
  · rw [integral_map heval.aemeasurable continuous_id.aestronglyMeasurable]
    exact integral_gaussianMarginal_eq_zero hnu I
  · intro p q
    have h : Measurable (fun z : I → ℝ => z p * z q) :=
      (measurable_pi_apply p).mul (measurable_pi_apply q)
    rw [integral_map heval.aemeasurable h.aestronglyMeasurable,
      integral_map heval.aemeasurable h.aestronglyMeasurable]
    exact (hmu.covariance p.1.1 q.1.1 p.1.2.1 p.1.2.2 q.1.2.1 q.1.2.2).trans
      (hnu.covariance p.1.1 q.1.1 p.1.2.1 p.1.2.2 q.1.2.1 q.1.2.2).symm

/-- For an admissible profile, the canonical law is realized by the constructed white-noise field. -/
theorem gaussianZeroShellLaw_eq_map {d : ℕ} {psi : Vec d → ℝ}
    (hpsi : IsShellProfile d psi) (a : ℝ) :
    gaussianZeroShellLaw d a psi =
      ProbabilityMeasure.map
        (⟨noiseLaw (GaussianNoiseIndex d), inferInstance⟩ : ProbabilityMeasure _)
        (gaussianZeroShellField d a psi) := by
  have hmap := isGaussianZeroShellLaw_map_field hpsi a
  have hex : ∃! mu : ProbabilityMeasure (ShellField d), IsGaussianZeroShellLaw d a psi mu :=
    ⟨_, hmap, fun _ h => isGaussianZeroShellLaw_unique h hmap⟩
  rw [gaussianZeroShellLaw, dite_eq_left hex]
  exact isGaussianZeroShellLaw_unique hex.choose_spec.1 hmap

end SpontaneousStochasticity.Gaussian
