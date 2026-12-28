module

public import Homogenization.Book.Ch03.ABK26.LocalCoarseGrainingAggregation
import Homogenization.Sobolev.Fractional.EuclideanWspLocalization
import Mathlib.Analysis.SpecificLimits.Basic

/-! # The p = 2 tile energies in the radial comparison -/

public section

namespace SpontaneousStochasticity.Radial

open Homogenization Homogenization.Book.Ch03.ABK26 MeasureTheory
open scoped ENNReal

private theorem radial_tile_energies_sq_eq {d : ℕ} (Q : TriadicCube d)
    (l : ℤ) (hl : l ≤ Q.scale) (a : Book.Ch02.CoeffOn (Book.Ch02.cubeDomain Q))
    (w : H1Function (openCubeSet Q)) :
    ((descendantsAtScale Q l).card : ℝ≥0∞)⁻¹ *
      (descendantsAtScale Q l).attach.sum (fun R =>
        (localSymmetricEnergyENorm R.1
          (a.restrictToSubcube (openCubeSet_subset_of_mem_descendantsAtScale hl R.2))
          (restrictH1ToSubcube w (openCubeSet_subset_of_mem_descendantsAtScale hl R.2))) ^
              (2 : ℝ)) = (localSymmetricEnergyENorm Q a w) ^ (2 : ℝ) := by
  let F : Vec d → ℝ≥0∞ := fun x => ENNReal.ofReal
    (vecDot (w.grad x) (matVecMul (symmPart (a.toCoeffField x)) (w.grad x)))
  simp only [localSymmetricEnergyENorm, Book.Ch02.CoeffOn.restrictToSubcube_toCoeffField,
    restrictH1ToSubcube_grad, ← ENNReal.rpow_mul,
    show (1 / 2 : ℝ) * 2 = 1 by norm_num, ENNReal.rpow_one]
  change ((descendantsAtScale Q l).card : ℝ≥0∞)⁻¹ *
    ∑ R ∈ (descendantsAtScale Q l).attach, (∫⁻ x, F x ∂normalizedCubeMeasure R.1) = _
  rw [Finset.sum_attach _ (fun R => ∫⁻ x, F x ∂normalizedCubeMeasure R)]
  change descendantsAtScaleENNAverage Q l (fun R => ∫⁻ x, F x ∂normalizedCubeMeasure R) = _
  rw [descendantsAtScaleENNAverage_eq_descendantsENNAverage Q l hl,
    descendantsENNAverage_lintegral_normalizedCubeMeasure_eq]

/-- At p = 2, the averaged squared energy at every depth equals the parent
energy. The only remaining factor is the square root of the geometric sum. -/
theorem exists_radial_energy_aggregation_constant :
    ∃ C : ℝ≥0∞, C < ∞ ∧
      ∀ (d : ℕ) [NeZero d] (Q : TriadicCube d) (n : ℤ) (hn : n ≤ Q.scale)
        (a : Book.Ch02.CoeffOn (Book.Ch02.cubeDomain Q)) (w : H1Function (openCubeSet Q)),
        weightedLocalSymmetricEnergyLp Q n hn a w
            ⟨1 / 16, by norm_num, by norm_num⟩ ⟨1 / 8, by norm_num, by norm_num⟩
            FiniteLpExponent.two = C * localSymmetricEnergyENorm Q a w := by
  let r := ENNReal.ofReal ((3 : ℝ) ^ (-(1 / 8 : ℝ)))
  have hr : r < 1 := by
    rw [← ENNReal.ofReal_one]
    change ENNReal.ofReal ((3 : ℝ) ^ (-(1 / 8 : ℝ))) < ENNReal.ofReal 1
    exact (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mpr
      (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num))
  let C := ((1 - r)⁻¹) ^ (1 / 2 : ℝ)
  have hC : C < ∞ := ENNReal.rpow_lt_top_of_nonneg (by norm_num)
    (ENNReal.inv_ne_top.mpr (ne_of_gt (tsub_pos_of_lt hr)))
  refine ⟨C, hC, ?_⟩
  intro d _ Q n hn a w
  have hpow (j : ℕ) : ENNReal.ofReal (Real.rpow 3 (-(1 / 8 * (j : ℝ)))) = r ^ j := by
    change ENNReal.ofReal ((3 : ℝ) ^ (-(1 / 8 * (j : ℝ)))) = _
    rw [← neg_mul]
    rw [Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3), Real.rpow_natCast,
      ENNReal.ofReal_pow (Real.rpow_nonneg (by norm_num) _)]
  have hsum :
      (weightedLocalSymmetricEnergyLp Q n hn a w
        ⟨1 / 16, by norm_num, by norm_num⟩ ⟨1 / 8, by norm_num, by norm_num⟩
        FiniteLpExponent.two) ^ (2 : ℝ) =
        (1 - r)⁻¹ * (localSymmetricEnergyENorm Q a w) ^ (2 : ℝ) := by
    have h := weightedLocalSymmetricEnergyLp_rpow_eq_tsum Q n hn a w
      ⟨1 / 16, by norm_num, by norm_num⟩ ⟨1 / 8, by norm_num, by norm_num⟩ FiniteLpExponent.two
    norm_num only [FiniteLpExponent.two_exponent, ENNReal.toReal_ofNat,
      show -((1 / 8 - 1 / 16 : ℝ) * 2) = -(1 / 8) by norm_num] at h
    have htile (j : ℕ) := radial_tile_energies_sq_eq Q (n - (j : ℤ)) (by omega) a w
    simp only [mul_assoc, htile, hpow, ENNReal.tsum_mul_right, ENNReal.tsum_geometric] at h
    exact h
  have hroot := congrArg (fun x : ℝ≥0∞ => x ^ (1 / 2 : ℝ)) hsum
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : 0 ≤ (1 / 2 : ℝ)),
    ← ENNReal.rpow_mul, ← ENNReal.rpow_mul, show (2 : ℝ) * (1 / 2) = 1 by norm_num,
    ENNReal.rpow_one, ENNReal.rpow_one] at hroot
  exact hroot

/-- If the symmetric part of the coefficient is νI, the parent energy is
√ν times the volume-normalized L² norm of the gradient. -/
theorem radial_local_energy_eq_gradient {d : ℕ} (Q : TriadicCube d)
    (a : Book.Ch02.CoeffOn (Book.Ch02.cubeDomain Q)) (w : H1Function (openCubeSet Q))
    {ν : ℝ} (hν : 0 ≤ ν)
    (hsym : ∀ᵐ x ∂normalizedCubeMeasure Q, symmPart (a.toCoeffField x) = scalarMatrix ν) :
    localSymmetricEnergyENorm Q a w = (ENNReal.ofReal ν) ^ (1 / 2 : ℝ) *
      eLpNorm (fun x => HilbertVec.ofVec (w.grad x)) 2 (normalizedCubeMeasure Q) := by
  have hw : MemLp (fun x => HilbertVec.ofVec (w.grad x)) 2 (normalizedCubeMeasure Q) := by
    rw [memLp_piLp_iff]
    exact fun i => w.grad_memL2_normalizedCubeMeasure i
  have hpoint : (fun x => ENNReal.ofReal
      (vecDot (w.grad x) (matVecMul (symmPart (a.toCoeffField x)) (w.grad x)))) =ᵐ[
        normalizedCubeMeasure Q]
      fun x => ENNReal.ofReal ν * ‖HilbertVec.ofVec (w.grad x)‖ₑ ^ (2 : ℝ) := by
    filter_upwards [hsym] with x hx
    rw [hx, matVecMul_scalarMatrix, vecDot_smul_right, ENNReal.ofReal_mul hν,
      ← ofReal_norm (HilbertVec.ofVec (w.grad x)),
      show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, ENNReal.rpow_natCast, ← ENNReal.ofReal_pow (norm_nonneg (HilbertVec.ofVec (w.grad x))),
      ← euclideanNorm_eq_norm_ofVec, euclideanNorm_sq]
    rfl
  rw [localSymmetricEnergyENorm, lintegral_congr_ae hpoint,
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : 0 ≤ (1 / 2 : ℝ)),
    eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num) hw.aestronglyMeasurable,
    ENNReal.toReal_ofNat]

end SpontaneousStochasticity.Radial
