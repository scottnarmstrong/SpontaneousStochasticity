module

public import SpontaneousStochasticity.Energy.Commutator
public import SpontaneousStochasticity.Interfaces.Energy
import SpontaneousStochasticity.Classical.CubeGeometry
import SpontaneousStochasticity.ZeroTraceNegativeNorm.CubeTransport

/-! # The rescaled commutator on the base cube -/

public section

namespace SpontaneousStochasticity.Energy

open Homogenization MeasureTheory Algsuperdiff.Section4.Support ZeroTraceNegativeNorm
open scoped ENNReal NNReal Matrix.Norms.Elementwise

private theorem energy_integral_abs_le_volume_mul_l2 {d : ℕ} {r : ℝ} (hr : 0 < r)
    {f : Vec d → ℝ} (hf : MemScalarL2 (openCube 0 r) f) :
    (∫ x in openCube 0 r, |f x|) ≤ r ^ d * normalizedL2On (openCube 0 r) f := by
  let Q := openCube (0 : Vec d) r
  let μ := volume.restrict Q
  have hvol : volume Q = ENNReal.ofReal (r ^ d) := Classical.volume_openCube_side 0 hr
  let : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr (hvol ▸ ENNReal.ofReal_ne_top)
  have hc : (2 : ℝ).HolderConjugate 2 := Real.HolderConjugate.two_two
  have hfa : MemLp (fun x => |f x|) (ENNReal.ofReal 2) μ := by
    simpa only [Real.norm_eq_abs, ENNReal.ofReal_ofNat] using hf.norm
  have hOne : MemLp (fun _ : Vec d => (1 : ℝ)) (ENNReal.ofReal 2) μ := memLp_const _
  have hb := integral_mul_le_Lp_mul_Lq_of_nonneg hc
    (ae_of_all μ fun x => abs_nonneg (f x)) (ae_of_all μ fun _ => zero_le_one) hfa hOne
  simp only [mul_one, Real.rpow_two, sq_abs, one_pow, integral_const, smul_eq_mul, measureReal_def,
    ← Real.sqrt_eq_rpow] at hb
  rw [show μ Set.univ = volume Q from Measure.restrict_apply_univ Q, hvol,
    ENNReal.toReal_ofReal (pow_nonneg hr.le _)] at hb
  refine hb.trans_eq ?_
  unfold normalizedL2On volumeAverage
  rw [hvol, ENNReal.toReal_ofReal (pow_nonneg hr.le _), Real.sqrt_mul (inv_nonneg.mpr (pow_nonneg hr.le _)),
    Real.sqrt_inv]
  change Real.sqrt (∫ x, f x ^ 2 ∂μ) * Real.sqrt (r ^ d) =
    r ^ d * ((Real.sqrt (r ^ d))⁻¹ * Real.sqrt (∫ x, f x ^ 2 ∂μ))
  have hroot : 0 < Real.sqrt (r ^ d) := Real.sqrt_pos.mpr (pow_pos hr d)
  have he : r ^ d * (Real.sqrt (r ^ d))⁻¹ = Real.sqrt (r ^ d) := by
    rw [← div_eq_mul_inv]
    exact (div_eq_iff hroot.ne').mpr (by rw [← sq, Real.sq_sqrt (pow_nonneg hr.le d)])
  rw [← mul_assoc, he, mul_comm]

/-- A unit-normalized small-cube weight gives a commutator bounded by the
scaled oscillation times the dimension and the scaled coefficient derivative. -/
theorem block_commutator_scaled {d : ℕ} (m : ℤ)
    (w : H1Function (openCube (0 : Vec d) ((3 : ℝ) ^ m))) {B : Vec d → Mat d}
    (hB : ContDiff ℝ 1 B) {φ : Vec d → ℝ} (hφ : ContDiff ℝ (⊤ : ℕ∞) φ)
    (hc : HasCompactSupport φ)
    (hs : tsupport φ ⊆ openCube (0 : Vec d) ((3 : ℝ) ^ m))
    {K : ℝ≥0} (hK : LipschitzWith K φ) (hφK : ∀ x, |φ x| + (3 : ℝ) ^ m * (K : ℝ) ≤ 1)
    {η : ℝ} (hη : 0 ≤ η)
    (hD : ∀ i j x, x ∈ openCube (0 : Vec d) ((3 : ℝ) ^ m) →
      ‖fderiv ℝ (fun y => B y i j) x‖ ≤ η / ((3 : ℝ) ^ m)) :
    let r := (3 : ℝ) ^ m
    let Q := openCube (0 : Vec d) r
    let c := volumeAverage Q w.toFun
    ‖(r ^ d)⁻¹ • (∫ x in Q, φ x • HilbertVec.ofVec (matVecMul (B x - B 0) (w.grad x)))‖ ≤
      (d : ℝ) ^ 2 * (2 * η) * (r⁻¹ * normalizedL2On Q (fun x => w x - c)) := by
  intro r Q c
  have hr : 0 < r := by dsimp only [r]; positivity
  have hQ : IsOpenBoundedConvexDomain Q := by
    change IsOpenBoundedConvexDomain (openCube (0 : Vec d) ((3 : ℝ) ^ m))
    rw [openCube_eq_translateSet_originCube, translateSet_zero]
    exact isOpenBoundedConvexDomain_openCubeSet _
  have hz : (0 : Vec d) ∈ Q := by
    rw [show Q = openCube (0 : Vec d) r from rfl, Classical.openCube_eq_supBall 0 hr]
    exact Metric.mem_ball_self (by positivity)
  have hK' : (K : ℝ) ≤ r⁻¹ := by
    rw [← one_div, le_div_iff₀ hr, mul_comm]
    exact (le_add_of_nonneg_left (abs_nonneg _)).trans (hφK 0)
  have hφ' (x : Vec d) : |φ x| ≤ 1 :=
    (le_add_of_nonneg_right (mul_nonneg hr.le K.2)).trans (hφK x)
  have hproj (i : Fin d) : ‖basisVec i‖ ≤ 1 := by
    refine (pi_norm_le_iff_of_nonneg (by norm_num)).mpr fun j => ?_
    by_cases h : j = i <;> simp [basisVec, h]
  have hdiff (i j : Fin d) : ContDiff ℝ 1 (fun x => B x i j) :=
    contDiff_pi.mp (contDiff_pi.mp hB i) j
  have hBdiff (i j : Fin d) (x : Vec d) (hx : x ∈ Q) : |B x i j - B 0 i j| ≤ η := by
    have hg := hQ.convex.norm_image_sub_le_of_norm_hasFDerivWithin_le
      (fun y _ => ((hdiff i j).differentiable one_ne_zero y).hasFDerivAt.hasFDerivWithinAt)
      (hD i j) hz hx
    rw [sub_zero, Real.norm_eq_abs] at hg
    have hx' : ‖x‖ < r / 2 := by
      rwa [show Q = openCube (0 : Vec d) r from rfl, Classical.openCube_eq_supBall 0 hr,
        Metric.mem_ball, dist_zero_right] at hx
    exact hg.trans ((mul_le_mul_of_nonneg_left (show ‖x‖ ≤ r by linarith only [hx', hr])
        (div_nonneg hη hr.le)).trans_eq (div_mul_cancel₀ η hr.ne'))
  have hder (i j : Fin d) (x : Vec d) (hx : x ∈ Q) :
      |φ x * (fderiv ℝ (fun y => B y i j) x) (basisVec j) +
        (B x i j - B 0 i j) * (fderiv ℝ φ x) (basisVec j)| ≤ 2 * η / r := by
    have hBij : |(fderiv ℝ (fun y => B y i j) x) (basisVec j)| ≤ η / r := by
      rw [← Real.norm_eq_abs]
      apply ((fderiv ℝ (fun y => B y i j) x).le_opNorm _).trans
      exact (mul_le_of_le_one_right (norm_nonneg _) (hproj j)).trans (hD i j x hx)
    have hφj : |(fderiv ℝ φ x) (basisVec j)| ≤ r⁻¹ := by
      rw [← Real.norm_eq_abs]
      refine ((fderiv ℝ φ x).le_opNorm _).trans ?_
      exact (mul_le_of_le_one_right (norm_nonneg _) (hproj j)).trans
        ((norm_fderiv_le_of_lipschitz ℝ hK).trans hK')
    refine (abs_add_le ..).trans ?_
    rw [abs_mul, abs_mul]
    exact (add_le_add (mul_le_mul (hφ' x) hBij (abs_nonneg _) zero_le_one)
      (mul_le_mul (hBdiff i j x hx) hφj (abs_nonneg _) hη)).trans_eq (by ring)
  have hcomm := block_commutator_integral_le hQ w c hφ hc hs hB
    (show 0 ≤ 2 * η / r by positivity) hder
  let : IsFiniteMeasure (volume.restrict Q) := hQ.isFiniteMeasure_restrict_volume
  have hosc : MemScalarL2 Q (fun x => w x - c) := w.memL2.sub (memLp_const c)
  have hb := energy_integral_abs_le_volume_mul_l2 hr hosc
  have hVol : 0 < r ^ d := pow_pos hr _
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hVol.le)]
  calc
    _ ≤ (r ^ d)⁻¹ * ((d : ℝ) ^ 2 * (2 * η / r) * (r ^ d * normalizedL2On Q (fun x => w x - c))) :=
      mul_le_mul_of_nonneg_left (hcomm.trans (mul_le_mul_of_nonneg_left hb (by positivity)))
        (inv_nonneg.mpr hVol.le)
    _ = _ := by field_simp

end SpontaneousStochasticity.Energy
