module

public import Homogenization.Multiscale.NormalizedNorms
public import Homogenization.Geometry.CubeMetric
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-! # The uniform cube measure is a product of uniform interval measures -/

public section

namespace SpontaneousStochasticity.Cellpair

open Homogenization MeasureTheory Set
open scoped ENNReal

/-- Uniform probability measure of the coordinate interval of an open cube. -/
@[expose] noncomputable def cubeIntervalMeasure {d : ℕ}
    (Q : Homogenization.TriadicCube d) (i : Fin d) : Measure ℝ :=
  (ENNReal.ofReal (cubeScaleFactor Q))⁻¹ •
    volume.restrict (Ioo (cubeCenter Q i - cubeRadius Q) (cubeCenter Q i + cubeRadius Q))

instance instCellpairCubeIntervalProbability {d : ℕ}
    (Q : Homogenization.TriadicCube d) (i : Fin d) :
    IsProbabilityMeasure (cubeIntervalMeasure Q i) where
  measure_univ := by
    have hr : 0 < cubeScaleFactor Q := zpow_pos (by norm_num : (0 : ℝ) < 3) _
    unfold cubeIntervalMeasure
    rw [Measure.smul_apply, Measure.restrict_apply_univ, Real.volume_Ioo,
      show cubeCenter Q i + cubeRadius Q - (cubeCenter Q i - cubeRadius Q) =
        cubeScaleFactor Q by rw [cubeScaleFactor_eq_two_mul_cubeRadius]; ring]
    exact ENNReal.inv_mul_cancel (ENNReal.ofReal_ne_zero_iff.mpr hr) ENNReal.ofReal_ne_top

/-- The probability normalization of Lebesgue measure on a cube is the
product of the one-dimensional probability measures on its coordinate intervals. -/
theorem normalizedCubeMeasure_eq_cellpair_product {d : ℕ}
    (Q : Homogenization.TriadicCube d) :
    normalizedCubeMeasure Q = Measure.pi (cubeIntervalMeasure Q) := by
  let I (i : Fin d) := Ioo (cubeCenter Q i - cubeRadius Q) (cubeCenter Q i + cubeRadius Q)
  have hopen : openCubeSet Q = univ.pi I := by
    rw [← ball_cubeCenter_eq_openCubeSet, ball_pi (cubeCenter Q) (cubeRadius_pos Q)]
    congr 1
    funext i
    exact Real.ball_eq_Ioo _ _
  have hr : 0 < cubeScaleFactor Q := zpow_pos (by norm_num : (0 : ℝ) < 3) _
  have hvol : ENNReal.ofReal ((cubeVolume Q)⁻¹) =
      ((ENNReal.ofReal (cubeScaleFactor Q))⁻¹) ^ d := by
    rw [cubeVolume_eq_scaleFactor_pow, ← inv_pow, ENNReal.ofReal_pow (inv_nonneg.mpr hr.le),
      ENNReal.ofReal_inv_of_pos hr]
  symm
  refine Measure.pi_eq (μ := cubeIntervalMeasure Q) (fun s hs => ?_)
  rw [normalizedCubeMeasure, cubeMeasure, volume_restrict_cubeSet_eq_volume_restrict_openCubeSet,
    hopen, Measure.smul_apply, hvol]
  change ((ENNReal.ofReal (cubeScaleFactor Q))⁻¹) ^ d •
      (Measure.pi (fun _ : Fin d => (volume : Measure ℝ))).restrict (univ.pi I) (univ.pi s) = _
  rw [Measure.restrict_pi_pi, Measure.pi_pi]
  simp only [cubeIntervalMeasure, Measure.smul_apply, smul_eq_mul]
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- An integral against a coordinate probability measure is the
corresponding interval integral divided by the common side length. -/
theorem integral_cellpair_cubeIntervalMeasure {d : ℕ}
    (Q : Homogenization.TriadicCube d) (i : Fin d) (f : ℝ → ℝ) :
    (∫ t, f t ∂cubeIntervalMeasure Q i) =
      (cubeScaleFactor Q)⁻¹ *
        ∫ t in (cubeCenter Q i - cubeRadius Q)..
          (cubeCenter Q i - cubeRadius Q + cubeScaleFactor Q), f t := by
  have hr : 0 < cubeScaleFactor Q := zpow_pos (by norm_num : (0 : ℝ) < 3) _
  have he : cubeCenter Q i - cubeRadius Q + cubeScaleFactor Q =
      cubeCenter Q i + cubeRadius Q := by rw [cubeScaleFactor_eq_two_mul_cubeRadius]; ring
  rw [cubeIntervalMeasure, integral_smul_measure, ← ENNReal.ofReal_inv_of_pos hr,
    ENNReal.toReal_ofReal (inv_nonneg.mpr hr.le), smul_eq_mul, he,
    intervalIntegral.integral_of_le (by linarith only [cubeRadius_pos Q]),
    restrict_Ioo_eq_restrict_Ioc]

end SpontaneousStochasticity.Cellpair
