module

public import SpontaneousStochasticity.Sharp.Interfaces
public import Algsuperdiff.Section4.Support.Dirichlet
import SpontaneousStochasticity.Viscous.Exist.Representative
import SpontaneousStochasticity.Classical.CubeGeometry
import SpontaneousStochasticity.Sharp.Elliptic.Variation
import SpontaneousStochasticity.Sharp.Elliptic.ShellBounds
import SpontaneousStochasticity.Brown.Mollification
import SpontaneousStochasticity.LocalBlock.DirichletSplit
import SpontaneousStochasticity.Perturb.SmoothLoad
import Algsuperdiff.Section5.Support.VecGauge

/-! # Pairing the change of occupation against a smooth Laplacian -/

public section

namespace SpontaneousStochasticity.Sharp.Elliptic

open Homogenization Homogenization.Book.Ch02 MeasureTheory Set Viscous
open Algsuperdiff.Section4.Support Algsuperdiff.Section5.Support Algsuperdiff.Frozen.Assumptions
open DivergenceFormProcess.Form
open scoped ENNReal Matrix.Norms.Elementwise

variable {d : ℕ}

/-- The volume factor in a bounded integral over the cube. -/
theorem abs_integral_cube_le {z : Vec d} {l B : ℝ} (hl : 0 < l)
    {f : Vec d → ℝ} (h : ∀ᵐ x ∂volume.restrict (openCube z l), |f x| ≤ B) :
    |∫ x in openCube z l, f x| ≤ B * l ^ d := by
  let : IsFiniteMeasure (volume.restrict (openCube z l)) := (viscousCube_domain z l).isFiniteMeasure_restrict_volume
  have hh := norm_integral_le_of_norm_le_const (f := f) (C := B) (h.mono fun x hx => by simpa only [Real.norm_eq_abs] using hx)
  rw [Real.norm_eq_abs, Measure.real, Measure.restrict_apply_univ,
    SpontaneousStochasticity.Classical.volume_openCube_side z hl, ENNReal.toReal_ofReal (by positivity)] at hh
  exact hh

/-- The dot product is bounded in terms of the two coordinate sup norms. -/
theorem abs_vecDot_le (a b : Vec d) : |vecDot a b| ≤ (d : ℝ) * ‖a‖ * ‖b‖ := by
  unfold vecDot
  calc
    _ ≤ ∑ i : Fin d, |a i * b i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _ : Fin d, ‖a‖ * ‖b‖ := Finset.sum_le_sum fun i _ => by
      rw [abs_mul, ← Real.norm_eq_abs, ← Real.norm_eq_abs]
      exact mul_le_mul (norm_le_pi_norm _ _) (norm_le_pi_norm _ _) (norm_nonneg _) (norm_nonneg _)
    _ = _ := by simp [mul_assoc]

/-- The coordinate gradient is bounded in the sup norm by the Fréchet derivative. -/
theorem gradient_norm_le (f : Vec d → ℝ) (x : Vec d) : ‖euclideanGradient f x‖ ≤ ‖fderiv ℝ f x‖ := by
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
  intro i
  have hi : ‖basisVec i‖ ≤ 1 := by
    apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
    intro k
    by_cases h : k = i <;> simp [basisVec, h]
  exact ((fderiv ℝ f x).le_opNorm _).trans (mul_le_of_le_one_right (norm_nonneg _) hi)

/-- The product drift load has a controlled Euclidean half-Hölder constant. -/
theorem drift_load_holder {m : ℤ} {T M H : ℝ} (hT : 0 ≤ T) (hM : 0 ≤ M) (hH : 0 ≤ H)
    (j : ShellSequence d) (p : Vec d → ℝ)
    (hl : 1 ≤ (3 : ℝ) ^ m)
    (hp : ∀ x ∈ openCube 0 ((3 : ℝ) ^ m), |p x| ≤ 2 * M)
    (hph : ∀ x ∈ openCube 0 ((3 : ℝ) ^ m), ∀ y ∈ openCube 0 ((3 : ℝ) ^ m),
      |p x - p y| ≤ H * M * (3 : ℝ) ^ (3 * (m : ℝ) / 2) * Real.sqrt (vecNorm (x - y)))
    (hb : ∀ x ∈ openCube 0 ((3 : ℝ) ^ m), ‖drift j x‖ ≤ T)
    (hbl : ∀ x ∈ openCube 0 ((3 : ℝ) ^ m), ∀ y ∈ openCube 0 ((3 : ℝ) ^ m),
      ‖drift j x - drift j y‖ ≤ T * ‖x - y‖) :
    let g := fun x => (2 * p x) • drift j x
    ∀ x ∈ openCube 0 ((3 : ℝ) ^ m), ∀ y ∈ openCube 0 ((3 : ℝ) ^ m),
      vecNorm (g x - g y) ≤ (2 * Real.sqrt d * T * M * (H + 2) * (3 : ℝ) ^ (3 * (m : ℝ) / 2)) *
        Real.sqrt (vecNorm (x - y)) := by
  intro g x hx y hy
  let l := (3 : ℝ) ^ m
  have hl₀ : 0 < l := by dsimp [l]; positivity
  have hxy : ‖x - y‖ ≤ l := by
    rw [SpontaneousStochasticity.Classical.openCube_eq_supBall 0 hl₀, Metric.mem_ball, dist_zero_right] at hx hy
    calc
      _ ≤ ‖x‖ + ‖y‖ := norm_sub_le _ _
      _ ≤ l := by linarith
  have hdist : ‖x - y‖ ≤ Real.sqrt l * Real.sqrt (vecNorm (x - y)) := by
    rw [← Real.sqrt_mul hl₀.le, ← Real.sqrt_sq (norm_nonneg (x - y))]
    apply Real.sqrt_le_sqrt
    rw [pow_two]
    exact mul_le_mul hxy (ShellField.norm_vec_le_vecNorm _) (norm_nonneg _) hl₀.le
  have hpowl : Real.sqrt l ≤ (3 : ℝ) ^ (3 * (m : ℝ) / 2) := by
    have hlm : 0 ≤ (m : ℝ) := by
      by_contra! h
      have hh := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num : (1 : ℝ) < 3) h
      rw [Real.rpow_intCast] at hh
      linarith
    rw [Real.sqrt_eq_rpow]
    dsimp [l]
    rw [← Real.rpow_intCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3)]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  have heq : g x - g y = (2 * (p x - p y)) • drift j x + (2 * p y) • (drift j x - drift j y) := by
    ext i
    simp only [g, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  calc
    _ ≤ Real.sqrt d * ‖g x - g y‖ := vecNorm_le_sqrt_dim_mul_norm _
    _ ≤ Real.sqrt d * (‖(2 * (p x - p y)) • drift j x‖ + ‖(2 * p y) • (drift j x - drift j y)‖) := by
      rw [heq]
      gcongr
      exact norm_add_le _ _
    _ ≤ _ := by
      simp only [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
      have hfirst := mul_le_mul (mul_le_mul_of_nonneg_left (hph x hx y hy) (by norm_num : (0 : ℝ) ≤ 2))
        (hb x hx) (norm_nonneg _) (by positivity)
      have hsecond := mul_le_mul (mul_le_mul_of_nonneg_left (hp y hy) (by norm_num : (0 : ℝ) ≤ 2))
        ((hbl x hx y hy).trans (mul_le_mul_of_nonneg_left (hdist.trans
          (mul_le_mul_of_nonneg_right hpowl (Real.sqrt_nonneg _))) hT)) (norm_nonneg _) (by positivity)
      refine (mul_le_mul_of_nonneg_left (add_le_add hfirst hsecond) (Real.sqrt_nonneg _)).trans_eq ?_
      ring

/-- The scalar-coefficient pairing with a smooth Laplacian reads the vector
load against the gradient of that test. -/
theorem constant_pairing {Q : Set (Vec d)} (hQ : IsOpen Q) {s : ℝ} (hs : 0 < s)
    (u : H10Function Q) (g : Vec d → Vec d)
    (hu : IsDivFormWeakSolutionOn (fun _ => s • (1 : Mat d)) Q u.toH1Function g)
    {w : Vec d → ℝ} (hw : interiorTest Q w) :
    (∫ x in Q, -euclideanCoordLaplacian w x * u.toH1Function.toFun x) =
      -s⁻¹ * ∫ x in Q, vecDot (g x) (euclideanGradient w x) := by
  have h := hu (H10Function.ofContDiff hQ hw.1 hw.2.1 hw.2.2)
  change (∫ x in Q, vecDot (matVecMul (s • (1 : Mat d)) (u.toH1Function.grad x))
    (euclideanGradient w x)) = _ at h
  simp_rw [smul_matVecMul, matVecMul_one, vecDot_smul_left, integral_const_mul] at h
  have hibp := Brown.brownian_integral_weak_laplacian u.toH1Function hw.1 hw.2.1 hw.2.2
  rw [← neg_eq_iff_eq_neg] at hibp
  have he : (∫ x in Q, -euclideanCoordLaplacian w x * u.toH1Function.toFun x) =
      -(∫ x in Q, u.toH1Function.toFun x * euclideanCoordLaplacian w x) := by
    rw [← integral_neg]
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun x => by ring
  rw [he, hibp]
  calc
    _ = s⁻¹ * (s * ∫ x in Q, vecDot (u.toH1Function.grad x) (euclideanGradient w x)) := by field_simp
    _ = _ := by
      change s * (∫ x in Q, vecDot (u.toH1Function.grad x) (euclideanGradient w x)) =
        -(∫ x in Q, vecDot (g x) (euclideanGradient w x)) at h
      rw [h]
      ring

end SpontaneousStochasticity.Sharp.Elliptic
