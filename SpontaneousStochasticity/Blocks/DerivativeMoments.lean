module

public import SpontaneousStochasticity.Blocks.Fields
public import Mathlib.MeasureTheory.Function.LpSeminorm.Defs
import SpontaneousStochasticity.Blocks.DerivativeTails
import SpontaneousStochasticity.Blocks.MomentTools
import SpontaneousStochasticity.Gridholder.ABK
import SpontaneousStochasticity.Shell.SampleSpace
import Algsuperdiff.Section5.Support.ShellPerturbation

/-! # Moments of the normalized block derivatives -/

public section

namespace SpontaneousStochasticity.Blocks

open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3.Cutoff
open Algsuperdiff.Section3.Provider.Stream Algsuperdiff.Section5.Support
open Homogenization Homogenization.IndependentSums MeasureTheory
open scoped Matrix.Norms.Elementwise

variable {d : ℕ}

private theorem blockDerivative_cube_nonempty (ell : ℤ) (z : Vec d) :
    Nonempty (openCube z ((3 : ℝ) ^ ell)) := ⟨⟨z, by
  intro i _
  change z i - (3 : ℝ) ^ ell / 2 < z i ∧ z i < z i + (3 : ℝ) ^ ell / 2
  exact ⟨sub_lt_self _ (by positivity), lt_add_of_pos_right _ (by positivity)⟩⟩⟩

private theorem measurable_shellField_deriv_sup (ell : ℤ) (z : Vec d) :
    Measurable (fun j : ShellField d =>
      ⨆ x : openCube z ((3 : ℝ) ^ ell), ShellField.matrixDerivativeNorm (j.deriv x.1)) := by
  let Q := openCube z ((3 : ℝ) ^ ell)
  let : Nonempty Q := blockDerivative_cube_nonempty ell z
  let D (j : ShellField d) (x : Q) := ShellField.matrixDerivativeNorm (j.deriv x.1)
  have hc (j : ShellField d) : Continuous (D j) :=
    ShellField.matrixDerivativeNorm_continuous.comp (j.deriv.continuous.comp continuous_subtype_val)
  have hb (j : ShellField d) : BddAbove (Set.range (D j)) := by
    refine ⟨localCubeDerivNorm ell (ShellField.translate z j), ?_⟩
    rintro _ ⟨x, rfl⟩
    exact matrixDerivativeNorm_deriv_le_localCubeDerivNorm_at z ell j
      ((Gridholder.gridholder_cubeSetAt_eq_openCube z ell).symm ▸ x.2)
  have hm (x : Q) : Measurable (fun j => D j x) :=
    (ShellField.matrixDerivativeNorm_continuous.comp (ShellField.continuous_eval_deriv x.1)).measurable
  exact measurable_ciSup_of_continuous hc hb hm

private theorem measurable_shellField_secondDeriv_sup (ell : ℤ) (z : Vec d) :
    Measurable (fun j : ShellField d =>
      ⨆ x : openCube z ((3 : ℝ) ^ ell), ShellField.matrixSecondDerivativeNorm (j.secondDeriv x.1)) := by
  let Q := openCube z ((3 : ℝ) ^ ell)
  let : Nonempty Q := blockDerivative_cube_nonempty ell z
  let H (j : ShellField d) (x : Q) := ShellField.matrixSecondDerivativeNorm (j.secondDeriv x.1)
  have hc (j : ShellField d) : Continuous (H j) :=
    ShellField.matrixSecondDerivativeNorm_continuous.comp
      (j.secondDeriv.continuous.comp continuous_subtype_val)
  have hb (j : ShellField d) : BddAbove (Set.range (H j)) := by
    refine ⟨localCubeSecondDerivNorm ell (ShellField.translate z j), ?_⟩
    rintro _ ⟨x, rfl⟩
    exact matrixSecondDerivativeNorm_secondDeriv_le_localCubeSecondDerivNorm_at z ell j
      ((Gridholder.gridholder_cubeSetAt_eq_openCube z ell).symm ▸ x.2)
  have hm (x : Q) : Measurable (fun j => H j x) :=
    (ShellField.matrixSecondDerivativeNorm_continuous.comp
      (ShellField.continuous_eval_secondDeriv x.1)).measurable
  exact measurable_ciSup_of_continuous hc hb hm

private theorem shellField_blockDerivativeSize_eq (ell : ℤ) (z : Vec d) (j : ShellField d) :
    blockDerivativeSize ell z j =
      (3 : ℝ) ^ ell * (⨆ x : openCube z ((3 : ℝ) ^ ell), ShellField.matrixDerivativeNorm (j.deriv x.1)) +
      (3 : ℝ) ^ (2 * ell) *
        (⨆ x : openCube z ((3 : ℝ) ^ ell), ShellField.matrixSecondDerivativeNorm (j.secondDeriv x.1)) := by
  let Q := openCube z ((3 : ℝ) ^ ell)
  have h₁ : fderiv ℝ j = j.deriv := funext fun x => (j.hasFDerivAt x).fderiv
  have h₂ : fderiv ℝ (fderiv ℝ j) = j.secondDeriv := by
    rw [h₁]
    exact funext fun x => (j.deriv_hasFDerivAt x).fderiv
  have he₁ := congrArg (fun F : Vec d → ShellField.MatrixDerivative d =>
     ⨆ x : Q, ShellField.matrixDerivativeNorm (F x.1)) h₁
  have he₂ := congrArg (fun F : Vec d → ShellField.MatrixSecondDerivative d =>
    ⨆ x : Q, ShellField.matrixSecondDerivativeNorm (F x.1)) h₂
  exact congrArg₂ (· + ·) (congrArg ((3 : ℝ) ^ ell * ·) he₁)
    (congrArg ((3 : ℝ) ^ (2 * ell) * ·) he₂)

private theorem shellField_blockDerivativeSize_measurable (ell : ℤ) (z : Vec d) :
    Measurable (fun j : ShellField d => blockDerivativeSize ell z j) := by
  simp_rw [shellField_blockDerivativeSize_eq]
  exact (measurable_const.mul (measurable_shellField_deriv_sup ell z)).add
    (measurable_const.mul (measurable_shellField_secondDeriv_sup ell z))

private theorem normalized_increment_derivativeSize_measurable (c : ℝ) (n b ell : ℤ)
    (z : Vec d) :
    Measurable (fun j : ShellSequence d =>
      blockDerivativeSize ell z (fun x => c • finiteShellIncrement j n b x)) := by
  let F (j : ShellSequence d) := ShellField.scale c (shellIncrement j n b)
  have hF : Measurable F := by
    refine Shell.measurable_shellField_iff_eval.2 fun x => ?_
    have heq (j : ShellSequence d) : F j x = c • ∑ k ∈ Finset.Ioc n b, j k x := by
      change ShellField.scale c (shellIncrement j n b) x = _
      rw [ShellField.scale_apply]
      rfl
    simp_rw [heq]
    let : MeasurableAdd₂ (Mat d) := inferInstanceAs (MeasurableAdd₂ (Fin d → Fin d → ℝ))
    exact (continuous_const_smul c : Continuous (fun A : Mat d => c • A)).measurable.comp
      (Finset.measurable_sum _ fun k _ =>
        (ShellField.measurable_eval x).comp (measurable_pi_apply k))
  have heq (j : ShellSequence d) : (fun x => c • finiteShellIncrement j n b x) = F j :=
    funext fun x => by
      change _ = ShellField.scale c (shellIncrement j n b) x
      rw [ShellField.scale_apply, shellIncrement_apply]
  simp_rw [heq]
  exact (shellField_blockDerivativeSize_measurable ell z).comp hF

private theorem blockDerivativeSize_nonneg (ell : ℤ) (z : Vec d) (f : Vec d → Mat d) :
    0 ≤ blockDerivativeSize ell z f := by
  unfold blockDerivativeSize
  exact add_nonneg
    (mul_nonneg (by positivity) (Real.iSup_nonneg fun _ => ShellField.matrixDerivativeNorm_nonneg _))
    (mul_nonneg (by positivity) (Real.iSup_nonneg fun _ =>
      ShellField.matrixSecondDerivativeNorm_nonneg _))

/-- The first line of the block moment estimate, on the full shell space. -/
theorem normalized_upperBlock_derivative_moment (d : ℕ) (cstar : ℝ) (hcstar : 0 < cstar) :
    ∃ gamma0 C : ℝ, 0 < gamma0 ∧ gamma0 ≤ 1 / 32 ∧ 0 < C ∧
      ∀ (gamma : ℝ), 0 < gamma → gamma ≤ gamma0 →
        ∀ (P : ProbabilityMeasure (ShellSequence d)) (hP : ShellLaw d gamma cstar P)
          (nu : {v : ℝ // 0 < v}) (m a b ell : ℤ),
          0 ≤ a → a < b → (b : ℝ) ≤ gamma⁻¹ → ell ≤ m + a + 1 →
          ∀ (z : Vec d) (p : ℝ), 1 ≤ p →
            eLpNorm (fun j => blockDerivativeSize ell z (normalizedUpperBlock P hP nu m b a j))
              (ENNReal.ofReal p) P.toMeasure ≤
                ENNReal.ofReal (C * Real.sqrt (p * gamma) * (3 : ℝ) ^ (ell - m - a)) := by
  obtain ⟨g0, K, hg0, hg032, hK, htail⟩ :=
    normalized_upperBlock_derivative_tail d cstar hcstar
  refine ⟨g0, gammaMomentConst 2 * K, hg0, hg032,
    mul_pos (gammaMomentConst_pos (by norm_num)) hK, ?_⟩
  intro gamma hgamma hsmall P hP nu m a b ell ha hab hb hell z p hp
  have h := htail gamma hgamma hsmall P hP nu m a b ell ha hab hb (by omega) z
  have hm := eLpNorm_le_of_gammaTwo
    (normalized_increment_derivativeSize_measurable (d := d)
      (effectiveDiffusivity P hP m nu : ℝ)⁻¹ (m + a) (m + b) ell z)
    (fun j => blockDerivativeSize_nonneg ell z (normalizedUpperBlock P hP nu m b a j))
    (by positivity : 0 < K * Real.sqrt gamma * (3 : ℝ) ^ (ell - m - a)) hp h
  refine hm.trans_eq (congrArg ENNReal.ofReal ?_)
  rw [Real.sqrt_mul (zero_lt_one.trans_le hp).le]
  ring

end SpontaneousStochasticity.Blocks
