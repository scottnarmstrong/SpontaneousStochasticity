module

public import SpontaneousStochasticity.Radial.Flux
public import SpontaneousStochasticity.Radial.Mollifier
import SpontaneousStochasticity.BlockDuality.OpenCube
import SpontaneousStochasticity.Classical.CubeGeometry

/-! # The source convolution at the center of the radial comparison cube -/

public section

namespace SpontaneousStochasticity.Radial

open Homogenization Homogenization.Book.Ch03.ABK26 MeasureTheory
open scoped ENNReal BigOperators

private theorem radial_mollifier_even {d : ℕ} (ζ : Vec d → ℝ)
    (hrad : ∀ {a b}, euclideanNorm a = euclideanNorm b → ζ a = ζ b) (m : ℤ) (x : Vec d) :
    radialMollifier ζ m (-x) = radialMollifier ζ m x := by
  unfold radialMollifier
  rw [smul_neg]
  have he (y : Vec d) : euclideanNorm (-y) = euclideanNorm y := by
    rw [← neg_one_smul ℝ y, euclideanNorm_smul, abs_neg, abs_one, one_mul]
  rw [hrad (he _)]

/-- The factor in the normalized test pairing is exactly the volume of the
parent cube times the cutoff mollifier, read at the centered argument. -/
theorem radial_flux_test_integral_eq {d : ℕ} (ζ : Vec d → ℝ)
    (hrad : ∀ {a b}, euclideanNorm a = euclideanNorm b → ζ a = ζ b) (m : ℤ)
    (f : Vec d → ℝ) :
    (∫ x, ((3 : ℝ) ^ d * ζ ((3 : ℝ) • (((3 : ℝ) ^ (m + 1))⁻¹ • x))) * f x
      ∂normalizedCubeMeasure (originCube d (m + 1))) =
      ∫ x in openCubeSet (originCube d (m + 1)), radialMollifier ζ m (-x) * f x := by
  let r := (3 : ℝ) ^ m
  let R := (3 : ℝ) ^ (m + 1)
  have hr : 0 < r := by dsimp [r]; positivity
  have hR : 0 < R := by dsimp [R]; positivity
  have hRr : R = r * 3 := zpow_add_one₀ (by norm_num : (3 : ℝ) ≠ 0) m
  have he (x : Vec d) : (3 : ℝ) • (R⁻¹ • x) = r⁻¹ • x := by
    rw [smul_smul, hRr]
    congr 1
    field_simp [hr.ne']
  change (∫ x, ((3 : ℝ) ^ d * ζ ((3 : ℝ) • (R⁻¹ • x))) * f x
    ∂normalizedCubeMeasure (originCube d (m + 1))) = _
  simp_rw [he]
  rw [BlockDuality.block_normalized_origin_eq_openCube, Classical.volume_openCube_side _ hR,
    BlockDuality.block_openCube_origin, integral_smul_measure,
    ← ENNReal.ofReal_inv_of_pos (pow_pos hR d), ENNReal.toReal_ofReal (inv_nonneg.mpr (pow_nonneg hR.le _)),
    smul_eq_mul]
  simp_rw [radial_mollifier_even ζ hrad m, radialMollifier, mul_assoc]
  rw [integral_const_mul, integral_const_mul, ← mul_assoc]
  have hc : (R ^ d)⁻¹ * (3 : ℝ) ^ d = (r ^ d)⁻¹ := by
    rw [hRr, mul_pow]
    field_simp [hr.ne']
  rw [hc]

private theorem radial_vector_enorm_le_coord_sum {d : ℕ} (x : Vec d) :
    ‖HilbertVec.ofVec x‖ₑ ≤ ∑ i, ENNReal.ofReal |x i| := by
  let A := ∑ i : Fin d, |x i|
  have hA : 0 ≤ A := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hi (i : Fin d) : |x i| ≤ A :=
    Finset.single_le_sum (f := fun i => |x i|) (fun _ _ => abs_nonneg _) (Finset.mem_univ i)
  have hs : ∑ i, ‖(HilbertVec.ofVec x) i‖ ^ 2 ≤ A ^ 2 := by
    calc
      _ = ∑ i, |x i| * |x i| := by simp only [Real.norm_eq_abs, pow_two]
      _ ≤ ∑ i, |x i| * A := Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hi i) (abs_nonneg _)
      _ = _ := by rw [← Finset.sum_mul, pow_two]
  rw [← ofReal_norm, ← ENNReal.ofReal_sum_of_nonneg (fun _ _ => abs_nonneg _)]
  apply ENNReal.ofReal_le_ofReal
  rw [PiLp.norm_eq_of_L2]
  exact (Real.sqrt_le_sqrt hs).trans_eq (Real.sqrt_sq hA)

/-- At side (3^{m+1}) the vector integral of the mollified flux error is
controlled by the normalized budget. The integral is the convolution of the
zero-extended flux error at the cube center. -/
theorem exists_radial_flux_centered (d : ℕ) (hd : 2 ≤ d) (ζ : Vec d → ℝ)
    (hζ : ContDiff ℝ (⊤ : ℕ∞) ζ) (hrad : ∀ {a b}, euclideanNorm a = euclideanNorm b → ζ a = ζ b) :
    letI : NeZero d := ⟨by omega⟩
    ∃ C : ℝ≥0∞, C < ∞ ∧ ∀ (m : ℤ),
      let k := m + 1
      let Q := originCube d k
      ∀ (a : Book.Ch02.CoeffOn (Book.Ch02.cubeDomain Q)) (ν σ : ℝ), 0 < ν → 0 < σ →
      (∀ᵐ x ∂normalizedCubeMeasure Q, symmPart (a.toCoeffField x) = scalarMatrix ν) →
      ∀ (g : Vec d → Vec d),
      MemCubeEuclideanFullWsp Q ⟨3 / 8, by norm_num, by norm_num⟩ FiniteLpExponent.two g →
      ∀ w v : H1Function (openCubeSet Q),
      IsForcedEquation Q a w g → IsScalarForcedEquation Q σ v g → HasH10Difference Q w v →
      (ENNReal.ofReal σ)⁻¹ * ‖HilbertVec.ofVec (fun i => ∫ x in openCubeSet Q,
        radialMollifier ζ m (-x) * matVecMul (a.toCoeffField x - scalarMatrix σ) (w.grad x) i)‖ₑ ≤
        C * radialComparisonBudget k a ν σ w g := by
  let : NeZero d := ⟨by omega⟩
  obtain ⟨A, hA, hf⟩ := exists_radial_flux_coordinates_centered d hd ζ hζ
  refine ⟨(d : ℝ≥0∞) * A, ENNReal.mul_lt_top (ENNReal.natCast_lt_top d) hA, ?_⟩
  intro m k Q a ν σ hν hσ hsym g hg w v hw hv htr
  let x : Vec d := fun i => ∫ y in openCubeSet Q,
    radialMollifier ζ m (-y) * matVecMul (a.toCoeffField y - scalarMatrix σ) (w.grad y) i
  have hc (i : Fin d) : (ENNReal.ofReal σ)⁻¹ * ENNReal.ofReal |x i| ≤
      A * radialComparisonBudget k a ν σ w g := by
    have h := hf k a ν σ hν hσ hsym g hg w v hw hv htr i
    rw [radial_flux_test_integral_eq ζ hrad m] at h
    exact h
  refine (mul_le_mul_right (radial_vector_enorm_le_coord_sum x) _).trans ?_
  rw [Finset.mul_sum, mul_assoc]
  exact (Finset.sum_le_sum fun i _ => hc i).trans_eq (by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul])

end SpontaneousStochasticity.Radial
