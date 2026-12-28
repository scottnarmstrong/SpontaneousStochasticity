module

public import SpontaneousStochasticity.Cellpair.CubeProductMeasure
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Homogenization.Sobolev.WeakDerivatives
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.MeasureTheory.Function.L2Space
import SpontaneousStochasticity.Cellpair.CoordinateResampling
import SpontaneousStochasticity.Cellpair.IntervalPoincare
import SpontaneousStochasticity.Cellpair.Variance
import Mathlib.Analysis.Calculus.Deriv.Pi
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Homogenization.Sobolev.FiniteLpExponent

/-! # Tensorization of the sharp interval bound on smooth cube data -/

public section

namespace SpontaneousStochasticity.Cellpair

open Homogenization MeasureTheory
open scoped ENNReal

private theorem cellpair_interval_probability_poincare {d : ℕ}
    (Q : Homogenization.TriadicCube d) (i : Fin d)
    {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f) :
    (∫ t, (f t - ∫ s, f s ∂cubeIntervalMeasure Q i) ^ 2 ∂cubeIntervalMeasure Q i) ≤
      (cubeScaleFactor Q / Real.pi) ^ 2 *
        ∫ t, deriv f t ^ 2 ∂cubeIntervalMeasure Q i := by
  have hr : 0 < cubeScaleFactor Q := zpow_pos (by norm_num : (0 : ℝ) < 3) _
  simp_rw [integral_cellpair_cubeIntervalMeasure]
  rw [mul_left_comm ((cubeScaleFactor Q / Real.pi) ^ 2)]
  exact mul_le_mul_of_nonneg_left (cellpair_interval_poincare_sq hr hf) (inv_nonneg.mpr hr.le)

private theorem cellpair_intervalProbability_memLp {d : ℕ}
    (Q : Homogenization.TriadicCube d) (i : Fin d) {f : ℝ → ℝ} (hf : Continuous f) :
    MemLp f 2 (cubeIntervalMeasure Q i) := by
  refine MemLp.smul_measure ?_ (ENNReal.inv_ne_top.mpr (ENNReal.ofReal_ne_zero_iff.mpr
    (zpow_pos (by norm_num : (0 : ℝ) < 3) Q.scale)))
  let a := cubeCenter Q i - cubeRadius Q
  let b := cubeCenter Q i + cubeRadius Q
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := a) (b := b)).exists_bound_of_continuousOn hf.continuousOn
  apply MemLp.of_bound hf.aestronglyMeasurable C
  filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioo (a := a) (b := b))]
    with x hx
  exact hC x (Set.Ioo_subset_Icc_self hx)

private theorem cellpair_slice_derivative {d : ℕ} {f : Vec d → ℝ}
    (hf : Differentiable ℝ f) (x : Vec d) (i : Fin d) (t : ℝ) :
    deriv (fun s => f (Function.update x i s)) t =
      fderiv ℝ f (Function.update x i t) (basisVec i) :=
  ((hf _).hasFDerivAt.comp_hasDerivAt t (hasDerivAt_update x i t)).deriv

private theorem cellpair_coordinate_integral_le {d : ℕ}
    (Q : Homogenization.TriadicCube (d + 1)) (i : Fin (d + 1))
    {f : Vec (d + 1) → ℝ} (hf : ContDiff ℝ 1 f) :
    (∫⁻ p, ENNReal.ofReal ((f (Function.update p.1 i p.2) - f p.1) ^ 2)
        ∂((normalizedCubeMeasure Q).prod (cubeIntervalMeasure Q i))) ≤
      (2 * ENNReal.ofReal ((cubeScaleFactor Q / Real.pi) ^ 2)) *
        ∫⁻ x, ENNReal.ofReal ((fderiv ℝ f x (basisVec i)) ^ 2) ∂normalizedCubeMeasure Q := by
  let μ := cubeIntervalMeasure Q
  let e := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (d + 1) => ℝ) i).symm
  let η := Measure.pi (fun j => μ (i.succAbove j))
  have he : MeasurePreserving e ((μ i).prod η) (normalizedCubeMeasure Q) := by
    rw [normalizedCubeMeasure_eq_cellpair_product]
    exact (measurePreserving_piFinSuccAbove μ i).symm
  let f' (x : Vec (d + 1)) := fderiv ℝ f x (basisVec i)
  let c := (cubeScaleFactor Q / Real.pi) ^ 2
  have hs (w : Vec d) (s t : ℝ) : Function.update (e (s, w)) i t = e (t, w) := by
    simp only [e, MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv, Equiv.coe_fn_mk, Fin.update_insertNth]
  have hin (w : Vec d) :
      (∫⁻ p : ℝ × ℝ, ENNReal.ofReal ((f (e (p.2, w)) - f (e (p.1, w))) ^ 2)
          ∂((μ i).prod (μ i))) ≤
        (2 * ENNReal.ofReal c) * ∫⁻ t, ENNReal.ofReal ((f' (e (t, w))) ^ 2) ∂μ i := by
    let g (t : ℝ) := f (e (t, w))
    have hgEq : g = fun t => f (Function.update (e (0, w)) i t) := by
      funext t
      rw [hs]
    have hg : ContDiff ℝ 1 g := by
      rw [hgEq]
      exact hf.comp (contDiff_update 1 _ _)
    have hg' (t : ℝ) : deriv g t = f' (e (t, w)) := by
      rw [hgEq, cellpair_slice_derivative (hf.differentiable (by decide)), hs]
    rw [cellpair_lintegral_sq_difference (μ i)
        (cellpair_intervalProbability_memLp Q i hg.continuous)]
    have h := cellpair_interval_probability_poincare Q i hg
    simp_rw [hg'] at h
    have hm := cellpair_intervalProbability_memLp Q i hg.continuous_deriv_one
    have hi : Integrable (fun t => (f' (e (t, w))) ^ 2) (μ i) := by
      simpa only [hg'] using hm.integrable_sq
    have hh := ENNReal.ofReal_le_ofReal h
    rw [ENNReal.ofReal_mul (sq_nonneg _), ofReal_integral_eq_lintegral_ofReal hi
      (Filter.Eventually.of_forall fun _ => sq_nonneg _)] at hh
    exact (mul_le_mul_right hh 2).trans_eq (by rw [mul_assoc])
  let A (p : Vec (d + 1) × ℝ) :=
    ENNReal.ofReal ((f (Function.update p.1 i p.2) - f p.1) ^ 2)
  have hfm : Measurable f := hf.continuous.measurable
  have hA : Measurable A := by
    unfold A
    fun_prop
  have hB : Measurable (fun x => ENNReal.ofReal (f' x ^ 2)) := by
    unfold f'
    fun_prop
  have hprod := (he.prod (MeasurePreserving.id (μ i))).lintegral_comp hA
  have hcomp := he.lintegral_comp hB
  have hleft :
      (∫⁻ p, A p ∂((normalizedCubeMeasure Q).prod (μ i))) =
        ∫⁻ w, ∫⁻ p : ℝ × ℝ,
          ENNReal.ofReal ((f (e (p.2, w)) - f (e (p.1, w))) ^ 2)
            ∂((μ i).prod (μ i)) ∂η := by
    rw [← hprod]
    have hm : Measurable (fun p : (ℝ × Vec d) × ℝ => A (e p.1, p.2)) :=
      hA.comp (he.prod (MeasurePreserving.id (μ i))).measurable
    change (∫⁻ p : (ℝ × Vec d) × ℝ, A (e p.1, p.2) ∂((μ i).prod η).prod (μ i)) = _
    rw [lintegral_prod _ hm.aemeasurable]
    rw [lintegral_prod_symm (fun p : ℝ × Vec d => ∫⁻ t, A (e p, t) ∂μ i)]
    · apply lintegral_congr
      intro w
      have hmw : Measurable (fun p : ℝ × ℝ =>
          ENNReal.ofReal ((f (e (p.2, w)) - f (e (p.1, w))) ^ 2)) := by fun_prop
      rw [lintegral_prod _ hmw.aemeasurable]
      apply lintegral_congr
      intro s
      apply lintegral_congr
      intro t
      change A (e (s, w), t) = _
      simp only [A, hs]
    · exact hm.lintegral_prod_right'.aemeasurable
  change (∫⁻ p, A p ∂((normalizedCubeMeasure Q).prod (μ i))) ≤
    (2 * ENNReal.ofReal c) * ∫⁻ x, ENNReal.ofReal (f' x ^ 2) ∂normalizedCubeMeasure Q
  have hmB : Measurable (fun p : ℝ × Vec d => ENNReal.ofReal (f' (e p) ^ 2)) :=
    hB.comp he.measurable
  rw [hleft, ← hcomp, lintegral_prod_symm _ hmB.aemeasurable,
    ← lintegral_const_mul _ hmB.lintegral_prod_left']
  exact lintegral_mono hin

private theorem cellpair_continuous_memLp_two {d : ℕ} (Q : Homogenization.TriadicCube d)
    {f : Vec d → ℝ} (hf : Continuous f) :
    MemLp f 2 (normalizedCubeMeasure Q) := by
  have hK := isCompact_closedBall (cubeCenter Q) (cubeRadius Q)
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hf.continuousOn
  let : Fact (volume (cubeSet Q) < ⊤) := ⟨volume_cubeSet_lt_top Q⟩
  unfold normalizedCubeMeasure cubeMeasure
  refine MemLp.smul_measure (MemLp.of_bound hf.aestronglyMeasurable C ?_) ENNReal.ofReal_ne_top
  filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_cubeSet Q)] with x hx
  exact hC x (cubeSet_subset_closedBall Q hx)

/-- On a cube, the one-dimensional Poincaré constants combine to give
the exact squared factor `d (r/π)²` of the §10 projection estimate. -/
theorem cellpair_smooth_cube_poincare_sq {d : ℕ} (Q : Homogenization.TriadicCube d)
    {f : Vec d → ℝ} (hf : ContDiff ℝ 1 f) :
    (∫ x, (f x - cubeAverage Q f) ^ 2 ∂normalizedCubeMeasure Q) ≤
      (d : ℝ) * (cubeScaleFactor Q / Real.pi) ^ 2 *
        ∑ i : Fin d, ∫ x, (fderiv ℝ f x (basisVec i)) ^ 2 ∂normalizedCubeMeasure Q := by
  cases d with
  | zero =>
    have hconst (x : Vec 0) : f x = f 0 := congrArg f (Subsingleton.elim _ _)
    simp only [cubeAverage_eq_integral_normalizedCubeMeasure, hconst, integral_const, Measure.real, normalizedCubeMeasure_apply_univ, ENNReal.toReal_one,
      one_smul, sub_self, zero_pow (by decide : (2 : ℕ) ≠ 0), Nat.cast_zero,
      zero_mul, le_rfl]
  | succ d =>
    let π := normalizedCubeMeasure Q
    let : IsProbabilityMeasure π := ⟨normalizedCubeMeasure_apply_univ Q⟩
    let μ := cubeIntervalMeasure Q
    let s (i : Fin (d + 1)) (x : Vec (d + 1)) := (fderiv ℝ f x (basisVec i)) ^ 2
    let c := (cubeScaleFactor Q / Real.pi) ^ 2
    have hs (i : Fin (d + 1)) : Integrable (s i) π :=
      (cellpair_continuous_memLp_two Q
        (continuous_clm_apply.mp (hf.continuous_fderiv (by decide)) (basisVec i))).integrable_sq
    have hFn := cellpair_continuous_memLp_two Q hf.continuous
    have h := cellpair_linIntegral_sq_difference_le_coordinate_sum μ hf.continuous.measurable
    rw [← normalizedCubeMeasure_eq_cellpair_product] at h
    rw [cellpair_lintegral_sq_difference π hFn] at h
    have hstep (i : Fin (d + 1)) :=
      cellpair_coordinate_integral_le Q i hf
    have hreal (i : Fin (d + 1)) :
        (∫⁻ x, ENNReal.ofReal (s i x) ∂π) = ENNReal.ofReal (∫ x, s i x ∂π) :=
      (ofReal_integral_eq_lintegral_ofReal (hs i)
        (Filter.Eventually.of_forall fun _ => sq_nonneg _)).symm
    have hsum := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin (d + 1))))
      (fun i _ => (hstep i).trans_eq (congrArg (fun z => 2 * ENNReal.ofReal c * z) (hreal i)))
    have hh := h.trans (mul_le_mul_right hsum ((d + 1 : ℕ) : ℝ≥0∞))
    rw [← Finset.mul_sum, ← ENNReal.ofReal_sum_of_nonneg
      (fun i _ => integral_nonneg (fun _ => sq_nonneg _))] at hh
    have he : (((d + 1 : ℕ) : ℝ≥0∞)) *
        (2 * ENNReal.ofReal c * ENNReal.ofReal (∑ i : Fin (d + 1), ∫ x, s i x ∂π)) =
      2 * ENNReal.ofReal ((d + 1 : ℕ) * c * ∑ i : Fin (d + 1), ∫ x, s i x ∂π) := by
      rw [ENNReal.ofReal_mul (mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)),
        ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
      dsimp only [c]
      ac_rfl
    rw [he] at hh
    have hle := (ENNReal.mul_le_mul_iff_right (by norm_num : (2 : ℝ≥0∞) ≠ 0)
      ENNReal.ofNat_ne_top).mp hh
    rw [cubeAverage_eq_integral_normalizedCubeMeasure]
    apply (ENNReal.ofReal_le_ofReal_iff ?_).mp hle
    exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _))
      (Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => sq_nonneg _)

end SpontaneousStochasticity.Cellpair
