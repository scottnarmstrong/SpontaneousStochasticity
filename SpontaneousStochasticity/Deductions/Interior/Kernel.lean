module

public import SpontaneousStochasticity.Brown.MollifyApprox
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
public import Homogenization.Sobolev.Foundations.EuclideanL2CZ

/-! # The uniform first derivative moment of the shrinking mollifiers -/

public section

namespace SpontaneousStochasticity.Deductions.Interior

open Brown Filter Homogenization MeasureTheory Metric Set
open scoped ENNReal Topology

noncomputable section

variable {d : ℕ}

/-- Radius of the mollifier at index `n`. -/
@[expose] def radius (δ : Ioi (0 : ℝ)) (n : ℕ) : ℝ := δ.1 / ((n : ℝ) + 1)

theorem radius_pos (δ : Ioi (0 : ℝ)) (n : ℕ) : 0 < radius δ n :=
  div_pos δ.2 (by positivity)

theorem radius_tendsto_zero (δ : Ioi (0 : ℝ)) :
    Tendsto (radius δ) atTop (𝓝 0) := by
  have ht : Tendsto (fun n : ℕ => (n : ℝ) + 1) atTop atTop :=
    tendsto_atTop_add_const_right atTop _ tendsto_natCast_atTop_atTop
  rw [show radius δ = fun n : ℕ => δ.1 * ((n : ℝ) + 1)⁻¹ from
    funext fun n => div_eq_mul_inv _ _]
  simpa only [mul_zero, Function.comp_def] using
    (tendsto_inv_atTop_zero.comp ht).const_mul δ.1

/-- Normalized compact kernel used for the interior mollification. -/
@[expose] def kernel (δ : Ioi (0 : ℝ)) (n : ℕ) : Vec d → ℝ :=
  (brownianMollifier δ n).normed volume

theorem kernel_smooth (δ : Ioi (0 : ℝ)) (n : ℕ) :
    ContDiff ℝ (⊤ : ℕ∞) (kernel (d := d) δ n) :=
  (brownianMollifier δ n).contDiff_normed

theorem kernel_compact (δ : Ioi (0 : ℝ)) (n : ℕ) :
    HasCompactSupport (kernel (d := d) δ n) :=
  (brownianMollifier δ n).hasCompactSupport_normed

theorem kernel_support (δ : Ioi (0 : ℝ)) (n : ℕ) :
    tsupport (kernel (d := d) δ n) = closedBall 0 (radius δ n) :=
  (brownianMollifier δ n).tsupport_normed_eq

private def unitRadius : Ioi (0 : ℝ) := ⟨1, zero_lt_one⟩

private theorem bump_rescale (δ : Ioi (0 : ℝ)) (n : ℕ) (x : Vec d) :
    brownianMollifier δ n x = brownianMollifier unitRadius 0 ((radius δ n)⁻¹ • x) := by
  let r := radius δ n
  have hr : r ≠ 0 := (radius_pos δ n).ne'
  rw [ContDiffBump.apply, ContDiffBump.apply]
  simp only [brownianMollifier, unitRadius, Nat.cast_zero, zero_add, div_one,
    sub_zero, smul_smul]
  change (someContDiffBumpBase (Vec d)).toFun (r / (r / 2)) ((r / 2)⁻¹ • x) =
    (someContDiffBumpBase (Vec d)).toFun (1 / (1 / 2)) (((1 / 2 : ℝ)⁻¹ * r⁻¹) • x)
  have hdiv : r / (r / 2) = 1 / (1 / 2 : ℝ) := by field_simp
  have hinv : (r / 2)⁻¹ = (1 / 2 : ℝ)⁻¹ * r⁻¹ := by field_simp
  rw [hdiv, hinv]

private theorem kernel_rescale (δ : Ioi (0 : ℝ)) (n : ℕ) (x : Vec d) :
    kernel δ n x = ((radius δ n) ^ Module.finrank ℝ (Vec d))⁻¹ *
      kernel unitRadius 0 ((radius δ n)⁻¹ • x) := by
  have hm := Measure.integral_comp_inv_smul_of_nonneg (μ := volume)
    (fun z : Vec d => brownianMollifier unitRadius 0 z) (radius_pos δ n).le
  simp only [smul_eq_mul] at hm
  simp_rw [← bump_rescale δ n] at hm
  unfold kernel
  rw [ContDiffBump.normed_def, ContDiffBump.normed_def, bump_rescale δ n x, hm]
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

private theorem coord_kernel_rescale (δ : Ioi (0 : ℝ)) (n : ℕ) (i : Fin d) (x : Vec d) :
    euclideanCoordDeriv i (kernel δ n) x =
      ((radius δ n) ^ Module.finrank ℝ (Vec d))⁻¹ * (radius δ n)⁻¹ *
        euclideanCoordDeriv i (kernel unitRadius 0) ((radius δ n)⁻¹ • x) := by
  let r := radius δ n
  let scale : Vec d →L[ℝ] Vec d := r⁻¹ • ContinuousLinearMap.id ℝ (Vec d)
  let f := kernel (d := d) unitRadius 0
  have hdiff : HasFDerivAt f (fderiv ℝ f (scale x)) (scale x) :=
    ((kernel_smooth unitRadius 0).differentiable (by simp) (scale x)).hasFDerivAt
  have hs := (hdiff.comp x scale.hasFDerivAt).const_mul (r ^ Module.finrank ℝ (Vec d))⁻¹
  have he : (fun y => (r ^ Module.finrank ℝ (Vec d))⁻¹ * f (scale y)) = kernel δ n :=
    funext fun y => (kernel_rescale δ n y).symm
  simp only [Function.comp_def] at hs
  rw [he] at hs
  unfold euclideanCoordDeriv
  rw [hs.fderiv]
  change (r ^ Module.finrank ℝ (Vec d))⁻¹ *
    fderiv ℝ f (r⁻¹ • x) (r⁻¹ • basisVec i) = _
  rw [map_smul, smul_eq_mul, mul_assoc]

/-- The first coordinate derivative has an L¹ bound inverse to the radius. -/
theorem kernel_derivative_L1 (i : Fin d) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ δ n (x : Vec d),
      Integrable (fun y => ‖euclideanCoordDeriv i (kernel δ n) (x - y)‖) volume ∧
      (∫ y, ‖euclideanCoordDeriv i (kernel δ n) (x - y)‖) = (radius δ n)⁻¹ * C := by
  let C := ∫ y, ‖euclideanCoordDeriv i (kernel unitRadius 0) y‖
  refine ⟨C, integral_nonneg (fun _ => norm_nonneg _), fun δ n x => ⟨?_, ?_⟩⟩
  · have hc := (hasCompactSupport_euclideanCoordDeriv (kernel_compact δ n) i).comp_homeomorph
      (Homeomorph.subLeft x)
    exact (((contDiff_euclideanCoordDeriv (kernel_smooth δ n) i).continuous.comp
      (continuous_const.sub continuous_id)).norm).integrable_of_hasCompactSupport hc.norm
  · rw [integral_sub_left_eq_self
      (fun z : Vec d => ‖euclideanCoordDeriv i (kernel δ n) z‖) volume x]
    have hr := radius_pos δ n
    simp_rw [coord_kernel_rescale δ n i, norm_mul,
      Real.norm_of_nonneg (show 0 ≤ ((radius δ n) ^ Module.finrank ℝ (Vec d))⁻¹ by positivity),
      Real.norm_of_nonneg (inv_nonneg.mpr hr.le), integral_const_mul]
    rw [Measure.integral_comp_inv_smul_of_nonneg (μ := volume)
      (fun y : Vec d => ‖euclideanCoordDeriv i (kernel unitRadius 0) y‖) hr.le, smul_eq_mul]
    change ((radius δ n ^ Module.finrank ℝ (Vec d))⁻¹ * (radius δ n)⁻¹) *
      (radius δ n ^ Module.finrank ℝ (Vec d) * C) = _
    field_simp

end

end SpontaneousStochasticity.Deductions.Interior
