module

public import Algsuperdiff.Frozen.Assumptions.ShellLawJ4
public import SpontaneousStochasticity.Statements.Defs.Gaussian.GaussianShellLaw
public import SpontaneousStochasticity.Statements.Defs.Gaussian.IsShellProfile
public import SpontaneousStochasticity.Statements.Defs.Gaussian.GaussianCstar
import SpontaneousStochasticity.Deductions.Nondeg.Forcing
import SpontaneousStochasticity.Gaussian.Profile.Autocorr
import SpontaneousStochasticity.Gaussian.Nondeg.Fourier.SymbolIntegral

/-! # Gaussian nondegeneracy by the stationary multiplier

The signed permutation integral and Plancherel give one d-th of the
profile mass in every direction. Summing the antisymmetric coefficients
then gives the nondegeneracy constant of the Gaussian example.
-/

public section

namespace SpontaneousStochasticity.Deductions.Nondeg

open Homogenization MeasureTheory Gaussian EuclideanProjection
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Frozen.Assumptions.ShellField

variable {d : ℕ} {psi : Vec d → ℝ} {a : ℝ}

private theorem coefficient_energy (a : ℝ) (e : Vec d) (l k : Fin d) :
    ‖j4_forcingCoefficient a e (l,k)‖ ^ 2 = (a / Real.sqrt 2) ^ 2 *
      (e k ^ 2 + e l ^ 2 - if l = k then 2 * e l ^ 2 else 0) := by
  let u := EuclideanSpace.single l (e k)
  let v := EuclideanSpace.single k (e l)
  have he : j4_forcingCoefficient a e (l,k) = (a / Real.sqrt 2) • (u - v) := by
    apply PiLp.ext
    intro i
    change (a / Real.sqrt 2) * ((if i = l then e k else 0) - (if i = k then e l else 0)) = _
    simp [u, v]
  rw [he, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, norm_sub_sq_real]
  simp only [u, v, PiLp.norm_single, Real.norm_eq_abs, sq_abs,
    EuclideanSpace.inner_single_left, PiLp.single_apply]
  by_cases h : l = k
  · subst k
    simp only [ite_true, starRingEnd_apply, star_trivial]
    ring
  · simp [h]

private theorem unit_sum (a : ℝ) (e : Vec d) (he : Homogenization.Book.Ch02.vecNorm e = 1) :
    ∑ p : Fin d × Fin d, ‖j4_forcingCoefficient a e p‖ ^ 2 = a ^ 2 * (d - 1 : ℝ) := by
  have hn := Homogenization.Book.Ch02.vecNorm_sq_eq_vecNormSq e
  rw [he, one_pow, vecNormSq, vecDot] at hn
  have hs : ∑ i, e i ^ 2 = 1 := by simpa only [pow_two] using hn.symm
  rw [Fintype.sum_prod_type]
  simp_rw [coefficient_energy, ← Finset.mul_sum]
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true,
    ← Finset.mul_sum, hs, mul_one]
  rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  ring

/-- The nondegeneracy calculation in Appendix A gives the prescribed
corrector energy for every unit vector. -/
theorem norm_sq_zeroShellPotentialCorrector_gaussian (hpsi : IsShellProfile d psi) (hd : 2 ≤ d)
    (a gamma : ℝ) (hJ1 : ShellLawJ1 d (gaussianShellLaw d gamma a psi))
    (hJ2 : ShellLawJ2 d (gaussianShellLaw d gamma a psi))
    (e : {e : Vec d // Homogenization.Book.Ch02.vecNorm e = 1}) :
    ‖zeroShellPotentialCorrector (gaussianShellLaw d gamma a psi)
      (zeroShellRegLaw_stationary_of_zeroShellLaw_stationary (gaussianShellLaw d gamma a psi) hJ1.stationary)
      e.1 (memLp_originForcing_of_j2_tail (gaussianShellLaw d gamma a psi) hJ2.gaussian_tail e.1 e.2)‖ ^ 2 =
        gaussianCstar d a psi * Real.log 3 := by
  let P := gaussianShellLaw d gamma a psi
  let hs := zeroShellRegLaw_stationary_of_zeroShellLaw_stationary P hJ1.stationary
  let hm := memLp_originForcing_of_j2_tail P hJ2.gaussian_tail e.1 e.2
  let q := zeroShellProjectedForcing P hs e.1 hm
  obtain ⟨hq, hp⟩ := forcing_projection hpsi gamma a e.1 hm hd hs
  have he (p : Fin d × Fin d) : ‖j4_vectorTransform hpsi gamma a q p‖ ^ 2 =
      ‖j4_forcingCoefficient a e.1 p‖ ^ 2 * (∫ x, psi x ^ 2) / (d : ℝ) := by
    unfold q
    rw [hp, norm_sq_euclideanGradientProjection_profile hd hpsi]
  change ‖-q‖ ^ 2 = _
  have hi : ‖j4_vectorTransform hpsi gamma a q‖ = ‖q‖ :=
    (j4_vectorChaosIsometry hpsi gamma a).norm_map ⟨q, hq⟩
  rw [norm_neg, ← hi, PiLp.norm_sq_eq_of_L2]
  change (∑ p, ‖j4_vectorTransform hpsi gamma a q p‖ ^ 2) = _
  simp_rw [he, ← Finset.sum_div, ← Finset.sum_mul, unit_sum a e.1 e.2]
  have hl := (Real.log_pos (show (1 : ℝ) < 3 by norm_num)).ne'
  rw [gaussianCstar, ← div_div, div_mul_cancel₀ _ hl]
  ring

/-- The Gaussian example in Appendix A satisfies J4 with the stated constant. -/
theorem shellLawJ4_gaussianShellLaw (hpsi : IsShellProfile d psi) (hd : 2 ≤ d) (ha : a ≠ 0)
    (gamma : ℝ) (hJ1 : ShellLawJ1 d (gaussianShellLaw d gamma a psi))
    (hJ2 : ShellLawJ2 d (gaussianShellLaw d gamma a psi)) :
    ShellLawJ4 d (gaussianShellLaw d gamma a psi) hd hJ1 hJ2 :=
  ⟨⟨gaussianCstar d a psi, gaussianCstar_pos hd hpsi ha,
    norm_sq_zeroShellPotentialCorrector_gaussian hpsi hd a gamma hJ1 hJ2⟩⟩

end SpontaneousStochasticity.Deductions.Nondeg
