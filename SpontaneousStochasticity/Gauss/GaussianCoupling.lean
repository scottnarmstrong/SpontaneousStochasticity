module

public import SpontaneousStochasticity.Brown.Path
import Mathlib.Probability.Distributions.Gaussian.Fernique

/-! # Coupling the Brownian marginals by their common standard Gaussian -/

public section

namespace SpontaneousStochasticity.Gauss

open Brown Homogenization MarkovProcess MeasureTheory ProbabilityTheory Set
open scoped BoundedContinuousFunction ENNReal NNReal

private theorem gaussian_standard_map_scale {d : ℕ} (a : ℝ) :
    (Measure.pi (fun _ : Fin d => gaussianReal 0 1)).map (fun x : Vec d => a • x) =
      Measure.pi (fun _ : Fin d => gaussianReal 0 ⟨a ^ 2, sq_nonneg a⟩) := by
  change (Measure.pi (fun _ : Fin d => gaussianReal 0 1)).map (fun x : Vec d => fun i => a * x i) = _
  rw [Measure.pi_map_pi (f := fun (_ : Fin d) (x : ℝ) => a * x)
    (fun _ => (continuous_const.mul continuous_id).measurable.aemeasurable)]
  simp only [gaussianReal_map_const_mul, mul_zero, mul_one]
  rfl

private theorem gaussian_coord_sq_integral {d : ℕ} (i : Fin d) :
    Integrable (fun x : Vec d => x i ^ 2) (Measure.pi (fun _ : Fin d => gaussianReal 0 1)) ∧ (∫ x : Vec d, x i ^ 2 ∂(Measure.pi (fun _ : Fin d => gaussianReal 0 1))) = 1 := by
  have hm : MeasurePreserving (Function.eval i : Vec d → ℝ) (Measure.pi (fun _ : Fin d => gaussianReal 0 1)) (gaussianReal 0 1) := by
    refine ⟨measurable_pi_apply i, ?_⟩
    rw [Measure.pi_map_eval]
    simp only [measure_univ, Finset.prod_const_one, one_smul]
  have hi : Integrable (fun y : ℝ => y ^ 2) (gaussianReal 0 1) := by
    have h := (IsGaussian.memLp_two_id (μ := gaussianReal 0 1) : MemLp id 2 (gaussianReal 0 1))
    convert h.integrable_mul h using 1
    funext y
    exact pow_two y
  have hvar : Var[fun y : ℝ => y; gaussianReal 0 1] = ((1 : ℝ≥0) : ℝ) :=
    variance_fun_id_gaussianReal
  rw [variance_eq_integral (by fun_prop), integral_id_gaussianReal] at hvar
  refine ⟨hm.integrable_comp_of_integrable hi, ?_⟩
  calc
    _ = ∫ y : ℝ, y ^ 2 ∂((Measure.pi fun _ : Fin d => gaussianReal 0 1).map (Function.eval i)) :=
      (integral_map hm.measurable.aemeasurable (by fun_prop : Continuous
        (fun y : ℝ => y ^ 2)).aestronglyMeasurable).symm
    _ = _ := by rw [hm.map_eq]; simpa only [sub_zero, NNReal.coe_one] using hvar

private theorem gaussian_euclideanNorm_mean {d : ℕ} (hd : 0 < d) :
    Integrable (fun x : Vec d => euclideanNorm x) (Measure.pi (fun _ : Fin d => gaussianReal 0 1)) ∧
      (∫ x : Vec d, euclideanNorm x ∂(Measure.pi (fun _ : Fin d => gaussianReal 0 1))) ≤ Real.sqrt d := by
  let a := Real.sqrt (d : ℝ)
  have ha : 0 < a := Real.sqrt_pos.2 (by exact_mod_cast hd)
  have hQ (x : Vec d) : euclideanNorm x ^ 2 = ∑ i : Fin d, x i ^ 2 := by
    rw [euclideanNorm_sq]
    simp only [vecNormSq, vecDot, pow_two]
  have hI : Integrable (fun x : Vec d => euclideanNorm x ^ 2) (Measure.pi (fun _ : Fin d => gaussianReal 0 1)) := by
    simp_rw [hQ]
    exact integrable_finsetSum _ fun i _ => (gaussian_coord_sq_integral i).1
  have hE : (∫ x : Vec d, euclideanNorm x ^ 2 ∂(Measure.pi (fun _ : Fin d => gaussianReal 0 1))) = a ^ 2 := by
    simp_rw [hQ]
    rw [integral_finsetSum _ (fun i _ => (gaussian_coord_sq_integral i).1)]
    simp only [(gaussian_coord_sq_integral _).2, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, mul_one, a, Real.sq_sqrt (Nat.cast_nonneg _)]
  have hJ : Integrable (fun x : Vec d => a / 2 + euclideanNorm x ^ 2 / (2 * a)) (Measure.pi (fun _ : Fin d => gaussianReal 0 1)) :=
    (integrable_const _).add (hI.div_const _)
  have hDom (x : Vec d) : euclideanNorm x ≤ a / 2 + euclideanNorm x ^ 2 / (2 * a) := by
    have hh : (euclideanNorm x - a / 2) * (2 * a) ≤ euclideanNorm x ^ 2 := by
      nlinarith only [sq_nonneg (euclideanNorm x - a)]
    linarith only [(le_div_iff₀ (show 0 < 2 * a by positivity)).2 hh]
  have hm : Continuous (euclideanNorm : Vec d → ℝ) := by
    have he : (euclideanNorm : Vec d → ℝ) = fun x => ‖HilbertVec.ofVec x‖ :=
      funext euclideanNorm_eq_norm_ofVec
    rw [he]
    exact (PiLp.continuous_toLp 2 _).norm
  have hN : Integrable (fun x : Vec d => euclideanNorm x) (Measure.pi (fun _ : Fin d => gaussianReal 0 1)) := by
    refine hJ.mono' hm.aestronglyMeasurable (Filter.Eventually.of_forall fun x => ?_)
    simpa only [Real.norm_of_nonneg (euclideanNorm_nonneg x)] using hDom x
  refine ⟨hN, (integral_mono hN hJ hDom).trans_eq ?_⟩
  rw [integral_add (integrable_const _) (hI.div_const _), integral_const, integral_div, hE,
    probReal_univ, smul_eq_mul, one_mul]
  change a / 2 + a ^ 2 / (2 * a) = a
  field_simp [ha.ne']
  norm_num

/-- The Brownian time marginal at any nonnegative time, in units of `R`,
is obtained by scaling the standard Gaussian. -/
theorem gaussian_brownian_test_as_scale {d : ℕ} (sigma : Set.Ioi (0 : ℝ))
    (t : ℝ≥0) (R : ℝ) (g : Vec d →ᵇ ℝ) :
    (∫ p, g (R⁻¹ • p t) ∂(brownianPathLaw sigma (0 : Vec d)).toMeasure) =
      ∫ x : Vec d, g ((Real.sqrt (2 * sigma.1 * (t : ℝ)) / R) • x) ∂(Measure.pi (fun _ : Fin d => gaussianReal 0 1)) := by
  let a := Real.sqrt (2 * sigma.1 * (t : ℝ))
  have hs : (⟨a ^ 2, sq_nonneg a⟩ : ℝ≥0) = brownianVarianceRate sigma * t := by
    apply NNReal.eq
    change a ^ 2 = (2 * sigma.1) * (t : ℝ)
    exact Real.sq_sqrt (mul_nonneg (mul_nonneg (by norm_num) sigma.property.le) t.coe_nonneg)
  have h := gaussian_standard_map_scale (d := d) a
  rw [hs] at h
  have hEval : Measurable (fun p : ContinuousPath (Vec d) => p t) :=
    (ContinuousPath.continuous_eval t).measurable
  have hG : Continuous (fun x : Vec d => g (R⁻¹ • x)) :=
    g.continuous.comp (by fun_prop : Continuous (fun x : Vec d => R⁻¹ • x))
  calc
    _ = ∫ y : Vec d, g (R⁻¹ • y) ∂(Measure.pi (fun _ : Fin d =>
        gaussianReal 0 (brownianVarianceRate sigma * t))) := by
      have hE := brownianPathLaw_map_eval_pi sigma (0 : Vec d) t
      simp only [Pi.zero_apply] at hE
      exact (integral_map hEval.aemeasurable hG.aestronglyMeasurable).symm.trans
        (congrArg (fun mu : Measure (Vec d) => ∫ y, g (R⁻¹ • y) ∂mu) hE)
    _ = ∫ x : Vec d, g (R⁻¹ • (a • x)) ∂(Measure.pi (fun _ : Fin d => gaussianReal 0 1)) := by
      have ha : Measurable (fun x : Vec d => a • x) := by fun_prop
      exact (congrArg (fun mu : Measure (Vec d) => ∫ y, g (R⁻¹ • y) ∂mu) h.symm).trans
        (integral_map ha.aemeasurable hG.aestronglyMeasurable)
    _ = _ := by simp only [smul_smul, inv_mul_eq_div, a]

/-- Difference of two Gaussian expectations under the common standard
Gaussian coupling. -/
theorem gaussian_test_scale_compare {d : ℕ} (hd : 0 < d) (g : Vec d →ᵇ ℝ)
    (K : ℝ) (hK : 0 ≤ K) (hLip : ∀ x y, |g x - g y| ≤ K * euclideanDist x y) (a b : ℝ) :
    |(∫ x : Vec d, g (a • x) ∂(Measure.pi (fun _ : Fin d => gaussianReal 0 1))) - (∫ x : Vec d, g (b • x) ∂(Measure.pi (fun _ : Fin d => gaussianReal 0 1)))| ≤
      K * |a - b| * Real.sqrt d := by
  obtain ⟨hI, hMean⟩ := gaussian_euclideanNorm_mean hd
  have hFun (c : ℝ) : Integrable (fun x : Vec d => g (c • x)) (Measure.pi (fun _ : Fin d => gaussianReal 0 1)) := by
    refine Integrable.of_bound (g.continuous.comp (by fun_prop : Continuous (fun x : Vec d => c • x))).aestronglyMeasurable
      ‖g‖ (Filter.Eventually.of_forall fun x => g.norm_coe_le_norm (c • x))
  rw [← integral_sub (hFun a) (hFun b)]
  apply abs_integral_le_integral_abs.trans
  calc
    _ ≤ ∫ x : Vec d, (K * |a - b|) * euclideanNorm x ∂(Measure.pi (fun _ : Fin d => gaussianReal 0 1)) := by
      apply integral_mono ((hFun a).sub (hFun b)).abs (hI.const_mul _)
      intro x
      calc
        _ ≤ K * euclideanDist (a • x) (b • x) := hLip _ _
        _ = _ := by
          change K * euclideanDist (a • x) (b • x) = K * |a - b| * euclideanNorm x
          rw [euclideanDist, ← sub_smul, euclideanNorm_smul, mul_assoc]
    _ ≤ _ := by
      rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left hMean (mul_nonneg hK (abs_nonneg _))

/-- The comparator Gaussian in the proposition is the standard Gaussian
scaled by `sqrt 2`. -/
theorem gaussian_target_test_as_scale {d : ℕ} (g : Vec d →ᵇ ℝ) :
    (∫ x, g x ∂(gaussianLaw (0 : Vec d) (Matrix.diagonal (fun _ => 2))
      (Matrix.PosSemidef.diagonal (fun _ => by norm_num))).toMeasure) =
      ∫ x : Vec d, g (Real.sqrt 2 • x) ∂(Measure.pi (fun _ : Fin d => gaussianReal 0 1)) := by
  have h := gaussian_standard_map_scale (d := d) (Real.sqrt 2)
  have he : (⟨(Real.sqrt (2 : ℝ)) ^ 2, sq_nonneg _⟩ : ℝ≥0) = 2 := by
    apply NNReal.eq
    exact Real.sq_sqrt (by norm_num)
  rw [he] at h
  rw [show (gaussianLaw (0 : Vec d) (Matrix.diagonal (fun _ => 2))
    (Matrix.PosSemidef.diagonal (fun _ => by norm_num))).toMeasure =
      Measure.pi (fun _ : Fin d => gaussianReal 0 2) from
    brownian_gaussianLaw_diagonal 0 2 (Matrix.PosSemidef.diagonal (fun _ => by norm_num))]
  have hh : Measurable (fun x : Vec d => Real.sqrt 2 • x) := by fun_prop
  exact (congrArg (fun mu : Measure (Vec d) => ∫ y, g y ∂mu) h.symm).trans
    (integral_map hh.aemeasurable g.continuous.aestronglyMeasurable)

end SpontaneousStochasticity.Gauss
