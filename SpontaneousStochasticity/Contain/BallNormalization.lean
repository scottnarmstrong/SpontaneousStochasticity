module

public import Homogenization.Sobolev.Foundations.Cutoff.Euclidean
public import Homogenization.Sobolev.H1.Definitions
public import Homogenization.Book.Ch02.Theorems.MatrixOperatorNorm
import SpontaneousStochasticity.Contain.Sobolev
import Homogenization.Sobolev.Foundations.DifferenceQuotient
import Algsuperdiff.StochasticProcess.Common.Regularity.Ported.BallForcing
import Homogenization.Book.Ch01.Theorems.MeanSquareDeviation

/-! # Normalized Sobolev norms on Euclidean balls -/

public section

namespace SpontaneousStochasticity.Contain

open Homogenization Homogenization.Book.Ch02 MeasureTheory
open Homogenization.Book.Ch01 (volume_euclideanBall_ne_top volume_euclideanBall_toReal_ne_zero)
open Algsuperdiff.StochasticProcess.Common.Regularity.Ported
open scoped ENNReal

variable {d : ℕ}

/-- The measure factor in the normalized real-exponent norm. -/
theorem containment_eLpNorm_inv_smul {μ : Measure (Vec d)} {f : Vec d → ℝ}
    (hf : AEStronglyMeasurable f μ) (m : ℝ≥0∞) {p : ℝ} (hp : 0 ≤ p) :
    eLpNorm f (ENNReal.ofReal p) (m⁻¹ • μ) =
      m ^ (-p⁻¹) * eLpNorm f (ENNReal.ofReal p) μ := by
  rw [eLpNorm_smul_measure_of_ne_top ENNReal.ofReal_ne_top f _ hf,
    one_div, ENNReal.toReal_inv, ENNReal.toReal_ofReal hp, ENNReal.inv_rpow, ENNReal.rpow_neg,
    smul_eq_mul]

/-- The subcritical gain exponent has reciprocal (1/2-1/(2d)). -/
theorem containment_gain_exponent_inv (hd : 2 ≤ d) :
    ((2 * (d : ℝ) / (d - 1))⁻¹) = (2 : ℝ)⁻¹ - (2 * (d : ℝ))⁻¹ := by
  have hd0 : 0 < (d : ℝ) := by exact_mod_cast (show 0 < d by omega)
  rw [inv_div]
  field_simp

/-- Conversion between the normalization factors on the two sides of the
subcritical Sobolev inequality. -/
theorem containment_gain_measure_factor (hd : 2 ≤ d) {m : ℝ≥0∞}
    (hm0 : m ≠ 0) (hmt : m ≠ ∞) :
    m ^ (-((2 * (d : ℝ) / (d - 1))⁻¹)) * m ^ ((2 * (d : ℝ))⁻¹) =
      m ^ ((d : ℝ)⁻¹) * m ^ (-(2 : ℝ)⁻¹) := by
  rw [← ENNReal.rpow_add _ _ hm0 hmt, ← ENNReal.rpow_add _ _ hm0 hmt, containment_gain_exponent_inv hd]
  congr 1
  rw [mul_inv]
  ring

/-- The (d)-th root of the volume of a Euclidean ball is proportional
to its radius, with the unit ball fixing the constant. -/
theorem containment_ball_volume_root [NeZero d] (z : Vec d) {R : ℝ} (hR : 0 < R) :
    volume (euclideanBall z R) ^ ((d : ℝ)⁻¹) =
      volume (euclideanBall (0 : Vec d) 1) ^ ((d : ℝ)⁻¹) * ENNReal.ofReal R := by
  have heq : volume (euclideanBall z R) =
      volume (euclideanBall (0 : Vec d) 1) * ENNReal.ofReal R ^ d := by
    calc
      _ = ENNReal.ofReal ((volume (euclideanBall z R)).toReal) :=
        (ENNReal.ofReal_toReal (volume_euclideanBall_ne_top z R)).symm
      _ = _ := by
        rw [volume_euclideanBall_toReal_eq_unit_mul_pow z hR]
        change ENNReal.ofReal ((volume (euclideanBall (0 : Vec d) 1)).toReal * R ^ d) = _
        rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal
          (volume_euclideanBall_ne_top _ _), ENNReal.ofReal_pow hR.le]
  rw [heq, ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
    ENNReal.pow_rpow_inv_natCast (NeZero.ne d) _]

/-- The Sobolev gain on balls with the volume averages used in the paper. -/
theorem containment_ball_sobolev_gain (d : ℕ) [NeZero d] (hd : 2 ≤ d) :
    ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ (z : Vec d) {R : ℝ}, 0 < R →
    ∀ u : H10Function (euclideanBall z R),
      let μ := (volume (euclideanBall z R))⁻¹ • volume.restrict (euclideanBall z R)
      eLpNorm u.toH1Function.toFun (ENNReal.ofReal (2 * d / (d - 1))) μ ≤
        C * ENNReal.ofReal R * eLpNorm (fun x => vecNorm (u.toH1Function.grad x)) 2 μ := by
  obtain ⟨S, hS⟩ := containment_sobolev_gain d hd
  let k := volume (euclideanBall (0 : Vec d) 1) ^ ((d : ℝ)⁻¹)
  have hk : k ≠ ∞ := ENNReal.rpow_ne_top_of_nonneg (by positivity)
    (volume_euclideanBall_ne_top _ _)
  refine ⟨(S : ℝ≥0∞) * k, ENNReal.mul_ne_top ENNReal.coe_ne_top hk, ?_⟩
  intro z R hR u μ
  let m := volume (euclideanBall z R)
  have hm0 : m ≠ 0 := by
    intro hm
    exact volume_euclideanBall_toReal_ne_zero z hR (by rw [show volume (euclideanBall z R) = 0 from hm, ENNReal.toReal_zero])
  have hmt : m ≠ ∞ := volume_euclideanBall_ne_top z R
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hq : 0 ≤ 2 * (d : ℝ) / (d - 1) := by
    exact div_nonneg (by positivity) (by linarith)
  have hg : AEStronglyMeasurable (fun x => vecNorm (u.toH1Function.grad x))
      (volume.restrict (euclideanBall z R)) := by
    have hh := (memHilbertVectorL2_hilbertifyVecField u.toH1Function.grad_memVectorL2).norm
    exact hh.aestronglyMeasurable.congr (Filter.Eventually.of_forall fun x =>
      (euclideanNorm_eq_norm_ofVec (u.toH1Function.grad x)).symm.trans (by
        rw [← sq_eq_sq₀ (euclideanNorm_nonneg _) (vecNorm_nonneg _), euclideanNorm_sq, vecNorm_sq_eq_vecNormSq]))
  change eLpNorm _ _ (m⁻¹ • _) ≤ (S : ℝ≥0∞) * k * ENNReal.ofReal R * eLpNorm _ _ (m⁻¹ • _)
  rw [containment_eLpNorm_inv_smul u.toH1Function.memL2.aestronglyMeasurable m hq,
    ← ENNReal.ofReal_ofNat (n := 2),
    containment_eLpNorm_inv_smul hg m (by norm_num : (0 : ℝ) ≤ 2),
    ENNReal.ofReal_ofNat]
  have h := hS (isOpen_euclideanBall z R) hmt u
  refine (mul_le_mul' le_rfl h).trans_eq ?_
  calc
    _ = (S : ℝ≥0∞) * (m ^ (-((2 * (d : ℝ) / (d - 1))⁻¹)) * m ^ ((2 * (d : ℝ))⁻¹)) *
        eLpNorm (fun x => vecNorm (u.toH1Function.grad x)) 2 (volume.restrict (euclideanBall z R)) := by dsimp only [m]; ac_rfl
    _ = _ := by
      rw [containment_gain_measure_factor hd hm0 hmt]
      change (S : ℝ≥0∞) * (volume (euclideanBall z R) ^ ((d : ℝ)⁻¹) * _) * _ = _
      rw [containment_ball_volume_root z hR]
      dsimp only [k]
      ac_rfl

/-- Read the normalized (L²) norm as the square root of the normalized
square integral. -/
theorem containment_eLpNorm_two_inv_smul {μ : Measure (Vec d)} {f : Vec d → ℝ}
    (hf : MemLp f 2 μ) {m : ℝ≥0∞} (hm0 : m ≠ 0) :
    eLpNorm f 2 (m⁻¹ • μ) = ENNReal.ofReal (Real.sqrt (m.toReal⁻¹ * ∫ x, f x ^ 2 ∂μ)) := by
  have hfin : eLpNorm f 2 (m⁻¹ • μ) ≠ ∞ := (hf.smul_measure
    (ENNReal.inv_ne_top.mpr hm0)).eLpNorm_ne_top
  rw [← ENNReal.ofReal_toReal hfin]
  congr 1
  apply (sq_eq_sq₀ ENNReal.toReal_nonneg (Real.sqrt_nonneg _)).mp
  have hnon := mul_nonneg (inv_nonneg.mpr (ENNReal.toReal_nonneg (a := m)))
    (integral_nonneg (μ := μ) fun x => sq_nonneg (f x))
  rw [Real.sq_sqrt hnon, ← ENNReal.ofReal_ofNat (n := 2),
    containment_eLpNorm_inv_smul hf.aestronglyMeasurable m (by norm_num : (0 : ℝ) ≤ 2),
    ENNReal.ofReal_ofNat, ENNReal.toReal_mul, mul_pow, ← ENNReal.toReal_pow,
    ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul,
    toReal_eLpNorm_two_sq_eq_integral_sq hf]
  norm_num [ENNReal.rpow_neg_one, ENNReal.toReal_inv]

end SpontaneousStochasticity.Contain
