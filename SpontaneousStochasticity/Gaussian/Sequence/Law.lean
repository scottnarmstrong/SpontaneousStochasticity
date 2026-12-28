module

public import Algsuperdiff.Frozen.Assumptions.ShellLawPrefix
public import SpontaneousStochasticity.Statements.Defs.Gaussian.ShellSequenceLawOf
import Homogenization.Ambient.BlockMatrix
import Mathlib.Probability.Independence.InfinitePi

/-!
# Marginals and symmetries of the product shell law

The construction gives the independence and marginal scaling in (J0) for any
zero-shell law. A measurable symmetry of that law extends to the full product
when the symmetry commutes with triadic scaling, as needed for (J3).
-/

public section

namespace SpontaneousStochasticity.Gaussian

open Algsuperdiff.Frozen.Assumptions
open Algsuperdiff.Frozen.Assumptions.ShellField
open Homogenization MeasureTheory ProbabilityTheory

variable {d : ℕ}

/-- The scale-zero action leaves every shell unchanged. -/
theorem triadicScale_zero_eq_id (gamma : ℝ) :
    triadicScale (d := d) gamma 0 = id := by
  funext j
  apply ShellField.ext
  intro x
  have hamplitude : Real.rpow 3 0 = 1 := Real.rpow_zero 3
  simp only [triadicScale_apply, Int.cast_zero, mul_zero, hamplitude, zpow_zero,
    inv_one, one_smul, id_eq]

/-- The law of coordinate `k` is the specified rescaling of the input law. -/
theorem shellMarginalLaw_shellSequenceLawOf (gamma : ℝ)
    (mu : ProbabilityMeasure (ShellField d)) (k : ℤ) :
    shellMarginalLaw (shellSequenceLawOf gamma mu) k = mu.map (triadicScale gamma k) := by
  apply ProbabilityMeasure.toMeasure_injective
  exact Measure.infinitePi_map_eval (fun n : ℤ ↦ (mu.map (triadicScale gamma n)).toMeasure) k

/-- The input law is recovered as the marginal at zero. -/
theorem zeroShellLaw_shellSequenceLawOf (gamma : ℝ)
    (mu : ProbabilityMeasure (ShellField d)) :
    zeroShellLaw (shellSequenceLawOf gamma mu) = mu := by
  rw [← shellMarginalLaw_zero, shellMarginalLaw_shellSequenceLawOf, triadicScale_zero_eq_id]
  exact ProbabilityMeasure.toMeasure_injective Measure.map_id

/-- The product shell law satisfies the parameter bounds and the independence
and scaling requirements of the shell-law prefix. -/
theorem shellLawPrefix_shellSequenceLawOf {gamma : ℝ}
    (hd : 2 ≤ d) (hγ : 0 < gamma) (hγ' : gamma ≤ 1 / 4)
    (mu : ProbabilityMeasure (ShellField d)) :
    ShellLawPrefix d gamma (shellSequenceLawOf gamma mu) := by
  refine ⟨hd, hγ, hγ', ?_, ?_⟩
  · exact iIndepFun_infinitePi
      (P := fun n : ℤ ↦ (mu.map (triadicScale gamma n)).toMeasure)
      (X := fun _ ↦ id) (fun _ ↦ measurable_id)
  · intro k
    rw [zeroShellLaw_shellSequenceLawOf, shellMarginalLaw_shellSequenceLawOf]

/-- Invariance under a measurable shell map passes to the product law if the
map commutes with all the scaling actions. -/
theorem map_shellSequenceLawOf_of_commute (gamma : ℝ)
    (mu : ProbabilityMeasure (ShellField d)) {A : ShellField d → ShellField d}
    (hA : Measurable A) (hcomm : ∀ n : ℤ, Function.Commute A (triadicScale gamma n))
    (hmu : mu.map A = mu) :
    (shellSequenceLawOf gamma mu).map (fun F n ↦ A (F n)) = shellSequenceLawOf gamma mu := by
  apply ProbabilityMeasure.toMeasure_injective
  change (Measure.infinitePi (fun n : ℤ ↦ (mu.map (triadicScale gamma n)).toMeasure)).map
      (fun F n ↦ A (F n)) = _
  rw [Measure.infinitePi_map_pi _ (fun _ ↦ hA)]
  have hmarginal (n : ℤ) :
      ((mu.map (triadicScale gamma n)).toMeasure).map A =
        (mu.map (triadicScale gamma n)).toMeasure := by
    have hscale := measurable_triadicScale (d := d) gamma n
    rw [ProbabilityMeasure.toMeasure_map, Measure.map_map hA hscale, (hcomm n).comp_eq,
      ← Measure.map_map hscale hA, ← ProbabilityMeasure.toMeasure_map, hmu]
  simp only [hmarginal, shellSequenceLawOf, ProbabilityMeasure.coe_mk]

/-- Signed-permutation conjugation commutes with triadic scaling by linearity
of both the domain and value transformations. -/
theorem rotate_commute_triadicScale (gamma : ℝ) (n : ℤ) (R : Mat d)
    (hR : IsSignedPermutationMatrix R) :
    Function.Commute (rotate R hR) (triadicScale gamma n) := by
  intro j
  apply ShellField.ext
  intro x
  simp only [rotate_apply, triadicScale_apply, matVecMul_smul, Matrix.mul_smul, Matrix.smul_mul]

/-- Negation commutes with triadic scaling. -/
theorem negate_commute_triadicScale (gamma : ℝ) (n : ℤ) :
    Function.Commute (negate (d := d)) (triadicScale gamma n) := by
  intro j
  apply ShellField.ext
  intro x
  simp only [negate_apply, triadicScale_apply, smul_neg]

/-- Signed-permutation invariance of the zero-shell law implies invariance
under the same conjugation of every shell. -/
theorem map_rotateSequence_shellSequenceLawOf (gamma : ℝ)
    (mu : ProbabilityMeasure (ShellField d)) (R : Mat d) (hR : IsSignedPermutationMatrix R)
    (hmu : mu.map (rotate R hR) = mu) :
    (shellSequenceLawOf gamma mu).map (rotateSequence R hR) = shellSequenceLawOf gamma mu :=
  map_shellSequenceLawOf_of_commute gamma mu (measurable_rotate R hR)
    (fun n ↦ rotate_commute_triadicScale gamma n R hR) hmu

/-- Negation invariance of the zero-shell law implies invariance under
simultaneous negation of the sequence. -/
theorem map_negateSequence_shellSequenceLawOf (gamma : ℝ)
    (mu : ProbabilityMeasure (ShellField d)) (hmu : mu.map negate = mu) :
    (shellSequenceLawOf gamma mu).map negateSequence = shellSequenceLawOf gamma mu :=
  map_shellSequenceLawOf_of_commute gamma mu measurable_negate
    (negate_commute_triadicScale gamma) hmu

end SpontaneousStochasticity.Gaussian
