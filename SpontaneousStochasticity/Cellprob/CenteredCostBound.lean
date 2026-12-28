module

public import SpontaneousStochasticity.Cellprob.PerturbedCost
public import SpontaneousStochasticity.Cellprob.UpperShellGauge
public import Algsuperdiff.Section3.Observable.Comparator
import Algsuperdiff.Frozen.Section24.UnitCubeMultiscale.Lambda.UnitCubeLambdaCharacterization
import Homogenization.Book.Ch02.Theorems.HomogenizationError.EllipticityControl
import Homogenization.Book.Ch03.ABK26.LocalCoarseGrainingResponse

/-! # The polynomial majorant for the centered cost -/

public section

namespace SpontaneousStochasticity.Cellprob

open Homogenization Homogenization.Book.Ch02 Homogenization.Book.Ch03.ABK26
open Algsuperdiff.Frozen.Section24 Algsuperdiff.Section3 Algsuperdiff.Section3.Cutoff
open Algsuperdiff.Section3.Observable

private theorem unitLambda_nonneg {d : ℕ} [NeZero d]
    (a : CoeffOn (cubeDomain (originCube d 0))) :
    0 ≤ unitCubeLambda (1 / 4) (.finite 2) a := by
  let Q := originCube d 0
  let F := rootPointwiseCoeffFamily Q a
  rw [unitCubeLambda_characterization _ _ _ F (rootPointwiseCoeffFamily_root_aeeq Q a)]
  exact lambdaSq_finite_nonneg Q F (by norm_num) (by norm_num)

/-- By sensitivity and inverse ellipticity, the centered cost times the
comparison diffusivity is bounded by the first power of the normalized
upper-shell budget and the fourth power of one plus the cutoff error. -/
theorem centeredCellCost_mul_sigma_le (d : ℕ) [NeZero d] (hd : 2 ≤ d) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {gamma : ℝ} (hg : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32)
        (A : ABKModel d) (j : OmegaReg d gamma) (m : ℤ),
        let Q := originCube d m
        let omega := Gauge.cutoffSampleOfOmegaReg hg.1 j
        let sigma := (Annealed.sigmaBar A m : ℝ)
        let Y := Book.Ch02.HomogenizationErrorOnCube Q (1 / 4) .infinity (.finite 2)
          (coefficientCutoffTriadicCoeffFamily A m omega)
          (isotropicComparatorMatrix (Annealed.sigmaBar A m))
        let B := (cellUpperShellBudget j m (0 : Vec d)).toReal
        let a := Cellpair.anchoredCellCoeff hg j (cubeDomain Q) ⟨A.nu, A.nu_pos⟩ false
        sigma * matrixNorm (Book.Ch02.sigmaStarInvCoarse (cubeDomain Q) a) ≤
          C * (1 + B / sigma) * (1 + Y) ^ (4 : ℕ) := by
  obtain ⟨C, hC, hcost⟩ := cellUnitCost_perturbation_bound d hd
  let D := 2 * (d : ℝ)
  have hD : 0 < D := by dsimp [D]; positivity
  refine ⟨6 * D * (1 + C * D), by positivity, ?_⟩
  intro gamma hg A j m Q omega sigma Y B a
  let U₀ := cubeDomain (originCube d 0)
  let a₀ := cellUnitCutoffCoeff A m omega
  let tail := cellUpperShellUnitPerturbation (hg.2.trans_lt (by norm_num)) j m 0
  let ell := (unitCubeLambda (1 / 4) (.finite 2) a₀)⁻¹
  let cost := matrixNorm (Book.Ch02.sigmaStarInvCoarse (cubeDomain Q) a)
  have hcost' : cost ≤ 6 * (1 + C * tail.gradientW1Infinity * ell) * ell :=
    (centeredCellCost_eq_unitPerturbedCost hg A j m).trans_le (hcost a₀ tail)
  have hsig : 0 < sigma := (Annealed.sigmaBar A m).2
  have hell : 0 ≤ ell := inv_nonneg.mpr (unitLambda_nonneg a₀)
  have hsigell : sigma * ell ≤ D * (1 + Y ^ 2) := by
    have H := cellUnit_inverseEllipticity_le_homogenizationError a₀ hsig
    change sigma * ell ≤ D * (1 + (unitCubeHomogenizationError (1 / 4) .infinity (.finite 2)
      (cellUnitCutoffCoeff A m omega) (isotropicComparatorMatrix (Annealed.sigmaBar A m))) ^ 2) at H
    rwa [cellUnitCutoff_error_eq] at H
  have hB : 0 ≤ B := ENNReal.toReal_nonneg
  have hY : 0 ≤ Y := by
    change 0 ≤ Real.rpow _ (1 / 2)
    rw [Real.rpow_eq_pow, ← Real.sqrt_eq_rpow]
    exact Real.sqrt_nonneg _
  let E := 1 + Y ^ 2
  let u := B / sigma
  have hE : 1 ≤ E := le_add_of_nonneg_right (sq_nonneg _)
  have hu : 0 ≤ u := div_nonneg hB hsig.le
  have htail0 : 0 ≤ tail.gradientW1Infinity := by
    unfold UnitCubeSkewW2Infinity.gradientW1Infinity
    exact ENNReal.toReal_nonneg.trans (le_max_left _ _)
  have htail : tail.gradientW1Infinity ≤ B :=
    cellUpperShellUnitPerturbation_gradient_le (hg.2.trans_lt (by norm_num)) j m 0
  have hBell : tail.gradientW1Infinity * ell ≤ u * (D * E) := by
    calc
      _ ≤ B * ell := mul_le_mul_of_nonneg_right htail hell
      _ ≤ B * (D * E / sigma) := mul_le_mul_of_nonneg_left
        ((le_div_iff₀ hsig).2 ((mul_comm _ _).trans_le hsigell)) hB
      _ = _ := by dsimp only [u]; ring
  have hprod : 1 + C * tail.gradientW1Infinity * ell ≤ (1 + C * D) * (1 + u) * E := by
    have hZ : 1 ≤ (1 + u) * E := one_le_mul_of_one_le_of_one_le (le_add_of_nonneg_right hu) hE
    have hA : C * D * (u * E) ≤ C * D * ((1 + u) * E) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) (zero_le_one.trans hE))
        (mul_nonneg hC.le hD.le)
    calc
      _ ≤ 1 + C * (u * (D * E)) := by
        rw [mul_assoc]
        exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hBell hC.le)
      _ = 1 + C * D * (u * E) := by ring
      _ ≤ (1 + u) * E + C * D * ((1 + u) * E) := add_le_add hZ hA
      _ = _ := by ring
  have hEpow : E ^ 2 ≤ (1 + Y) ^ (4 : ℕ) := by
    have hE' : E ≤ (1 + Y) ^ 2 := by dsimp [E]; nlinarith only [hY]
    exact (pow_le_pow_left₀ (zero_le_one.trans hE) hE' 2).trans_eq (by ring)
  calc
    _ ≤ sigma * (6 * (1 + C * tail.gradientW1Infinity * ell) * ell) :=
      mul_le_mul_of_nonneg_left hcost' hsig.le
    _ = 6 * (1 + C * tail.gradientW1Infinity * ell) * (sigma * ell) := by ring
    _ ≤ (6 * ((1 + C * D) * (1 + u) * E)) * (D * E) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hprod (by norm_num)) hsigell
        (mul_nonneg hsig.le hell) (by positivity)
    _ = (6 * D * (1 + C * D)) * (1 + u) * E ^ 2 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hEpow (by positivity)

end SpontaneousStochasticity.Cellprob
