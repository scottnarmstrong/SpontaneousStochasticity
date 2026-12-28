module

public import SpontaneousStochasticity.Cellpair.HolderProjection
public import SpontaneousStochasticity.Fractional.FrozenCarrier
import SpontaneousStochasticity.Cellpair.Variance
import Mathlib.MeasureTheory.Integral.Lebesgue.Map

/-! # The fractional mean-subtraction bound on a single cell -/

public section

namespace SpontaneousStochasticity.Cellpair

open Homogenization MeasureTheory
open scoped ENNReal

/-- On one cell the squared oscillation is bounded by the local
fractional difference integral, with the diameter raised to `d+2θ` and
the reciprocal volume from mean subtraction. -/
theorem cellpair_cell_fractional_sq_le {d : ℕ} [NeZero d]
    (Q : Homogenization.TriadicCube d) {θ : ℝ} (hθ : 0 < θ)
    {f : Vec d → ℝ} (hf : MemLp f 2 (volume.restrict (openCubeSet Q))) :
    ENNReal.ofReal (∫ x in openCubeSet Q, (f x - cubeAverage Q f) ^ 2) ≤
      ENNReal.ofReal
        ((Real.sqrt (d : ℝ) * cubeScaleFactor Q) ^ ((d : ℝ) + 2 * θ) / (2 * cubeVolume Q)) *
      ∫⁻ x in openCubeSet Q, ∫⁻ y in openCubeSet Q,
        ENNReal.ofReal ((f x - f y) ^ 2 / ‖HilbertVec.ofVec (x - y)‖ ^ ((d : ℝ) + 2 * θ)) := by
  let U := openCubeSet Q
  let ν := (volume : Measure (Vec d)).restrict U
  let μ := normalizedCubeMeasure Q
  let c := ENNReal.ofReal (cubeVolume Q)
  let A := Real.sqrt (d : ℝ) * cubeScaleFactor Q
  have hA : 0 ≤ A := mul_nonneg (Real.sqrt_nonneg _) (by rw [cubeScaleFactor_eq_two_mul_cubeRadius]; positivity [cubeRadius_pos Q])
  let q := (d : ℝ) + 2 * θ
  have hc : c ≠ 0 := ENNReal.ofReal_ne_zero_iff.mpr (cubeVolume_pos Q)
  have hc' : c ≠ ⊤ := ENNReal.ofReal_ne_top
  have hμ : μ = c⁻¹ • ν := by
    change normalizedCubeMeasure Q = _
    rw [normalizedCubeMeasure, cubeMeasure, volume_restrict_cubeSet_eq_volume_restrict_openCubeSet,
      ENNReal.ofReal_inv_of_pos (cubeVolume_pos Q)]
  let : IsProbabilityMeasure μ := ⟨normalizedCubeMeasure_apply_univ Q⟩
  have hfμ : MemLp f 2 μ := by
    rw [hμ]
    exact hf.smul_measure (ENNReal.inv_ne_top.mpr hc)
  let D (x y : Vec d) := ENNReal.ofReal ((f x - f y) ^ 2)
  have hm : AEMeasurable (fun p : Vec d × Vec d => D p.2 p.1) (μ.prod μ) := by
    have h₁ := (hfμ.comp_measurePreserving (measurePreserving_fst (μ := μ) (ν := μ))).aestronglyMeasurable
    have h₂ := (hfμ.comp_measurePreserving (measurePreserving_snd (μ := μ) (ν := μ))).aestronglyMeasurable
    exact ((h₂.aemeasurable.sub h₁.aemeasurable).pow_const 2).ennreal_ofReal
  have hid := cellpair_lintegral_sq_difference μ hfμ
  rw [lintegral_prod _ hm] at hid
  change (∫⁻ x, ∫⁻ y, D y x ∂μ ∂μ) =
    2 * ENNReal.ofReal (∫ x, (f x - ∫ y, f y ∂μ) ^ 2 ∂μ) at hid
  have hmean : (∫ y, f y ∂μ) = cubeAverage Q f :=
    (cubeAverage_eq_integral_normalizedCubeMeasure Q f).symm
  have hint : (∫ x, (f x - cubeAverage Q f) ^ 2 ∂μ) =
      (cubeVolume Q)⁻¹ * ∫ x, (f x - cubeAverage Q f) ^ 2 ∂ν := by
    rw [hμ, integral_smul_measure]
    simp only [c, ENNReal.toReal_inv, ENNReal.toReal_ofReal (cubeVolume_pos Q).le, smul_eq_mul]
  let J := ENNReal.ofReal (∫ x, (f x - cubeAverage Q f) ^ 2 ∂ν)
  let I := ∫⁻ x, ∫⁻ y, D x y ∂ν ∂ν
  have hsym (x y : Vec d) : D y x = D x y := by unfold D; rw [← neg_sub, neg_sq]
  simp_rw [hsym] at hid
  rw [hmean, hint, ENNReal.ofReal_mul (inv_nonneg.mpr (cubeVolume_pos Q).le),
    ENNReal.ofReal_inv_of_pos (cubeVolume_pos Q)] at hid
  have hs : (∫⁻ x, ∫⁻ y, D x y ∂μ ∂μ) = c⁻¹ * (c⁻¹ * I) := by
    rw [hμ, lintegral_smul_measure]
    simp_rw [lintegral_smul_measure, smul_eq_mul]
    congr 1
    apply lintegral_const_mul'
    exact ENNReal.inv_ne_top.mpr hc
  change _ = 2 * (c⁻¹ * J) at hid
  rw [hs] at hid
  have hJ : J = (2 * c)⁻¹ * I := by
    have hmul := congrArg (fun x => c * x) hid
    have hmul' : c⁻¹ * I = 2 * J := by
      have hcancel : c * (2 * (c⁻¹ * J)) = 2 * J := by
        rw [mul_left_comm c 2, ← mul_assoc c, ENNReal.mul_inv_cancel hc hc', one_mul]
      rw [hcancel, ← mul_assoc, ENNReal.mul_inv_cancel hc hc', one_mul] at hmul
      exact hmul
    rw [ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inr hc), mul_assoc, hmul', ← mul_assoc,
      ENNReal.inv_mul_cancel (by norm_num : (2 : ℝ≥0∞) ≠ 0) ENNReal.ofNat_ne_top, one_mul]
  let W (x y : Vec d) :=
    ENNReal.ofReal ((f x - f y) ^ 2 / ‖HilbertVec.ofVec (x - y)‖ ^ q)
  have hIq : I ≤ ENNReal.ofReal (A ^ q) * ∫⁻ x, ∫⁻ y, W x y ∂ν ∂ν := by
    have hpoint : ∀ᵐ x ∂ν, ∀ᵐ y ∂ν, D x y ≤ ENNReal.ofReal (A ^ q) * W x y := by
      filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_openCubeSet Q)] with x hx
      filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_openCubeSet Q)] with y hy
      by_cases hxy : x = y
      · simp [D, hxy]
      have hp : 0 < ‖HilbertVec.ofVec (x - y)‖ := by
        apply norm_pos_iff.mpr
        intro h
        apply hxy
        have h0 := congrArg HilbertVec.toVec h
        exact sub_eq_zero.mp h0
      have hle := Real.rpow_le_rpow hp.le
        (cellpair_euclidean_diameter_le Q (openCubeSet_subset_cubeSet Q hx)
          (openCubeSet_subset_cubeSet Q hy)) (show 0 ≤ q by dsimp [q]; positivity)
      rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hA _)]
      apply ENNReal.ofReal_le_ofReal
      rw [← mul_div_assoc, le_div_iff₀ (Real.rpow_pos_of_pos hp _)]
      simpa only [mul_comm (A ^ q)] using mul_le_mul_of_nonneg_left hle (sq_nonneg (f x - f y))
    change I ≤ _
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    apply lintegral_mono_ae
    filter_upwards [hpoint] with x hx
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact lintegral_mono_ae hx
  change J ≤ _
  rw [hJ]
  refine (mul_le_mul_right hIq ((2 * c)⁻¹)).trans_eq ?_
  have hfactor : (2 * c)⁻¹ * ENNReal.ofReal (A ^ q) =
      ENNReal.ofReal (A ^ q / (2 * cubeVolume Q)) := by
    rw [mul_comm, div_eq_mul_inv, ENNReal.ofReal_mul (Real.rpow_nonneg hA _),
      ENNReal.ofReal_inv_of_pos (by positivity [cubeVolume_pos Q]), ENNReal.ofReal_mul
        (by norm_num : (0 : ℝ) ≤ 2), ENNReal.ofReal_ofNat]
  rw [← mul_assoc, hfactor]

end SpontaneousStochasticity.Cellpair
