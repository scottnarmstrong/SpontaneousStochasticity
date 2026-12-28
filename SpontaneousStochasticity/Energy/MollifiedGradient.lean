module

public import SpontaneousStochasticity.Radial.Mollifier
public import SpontaneousStochasticity.Statements.Defs.OpenCube
public import Homogenization.Sobolev.H1.BasicLemmas
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import SpontaneousStochasticity.Classical.CubeGeometry

/-! # The spatial derivative of the mollified weak potential -/

public section

namespace SpontaneousStochasticity.Energy

open MeasureTheory Homogenization Radial
open scoped ENNReal Convolution

/-- Inside the cube, when the shifted test kernel is supported there,
the derivative of the convolution is the convolution of the weak derivative. -/
theorem block_mollification_fderiv_coord {d : ℕ} {Q : Set (Vec d)}
    (hQ : MeasurableSet Q) (w : H1Function Q) {k : Vec d → ℝ}
    (hk : ContDiff ℝ (⊤ : ℕ∞) k) (hkc : HasCompactSupport k)
    (x : Vec d) (hs : tsupport (fun y => k (x - y)) ⊆ Q) (i : Fin d) :
    fderiv ℝ (k ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] Q.indicator w.toFun) x (basisVec i) =
      ∫ y in Q, k (x - y) * w.grad y i := by
  let L : ℝ →L[ℝ] ℝ →L[ℝ] ℝ := ContinuousLinearMap.lsmul ℝ ℝ
  let φ (y : Vec d) := k (x - y)
  let v := Q.indicator w.toFun
  have hk1 := hk.of_le (show (1 : WithTop ℕ∞) ≤ (⊤ : ℕ∞) by simp)
  have hv : LocallyIntegrable v volume :=
    ((memLp_indicator_iff_restrict hQ).mpr w.memL2).locallyIntegrable (by norm_num)
  have hd := hkc.hasFDerivAt_convolution_left L hk1 hv x
  have hφ : ContDiff ℝ (⊤ : ℕ∞) φ := hk.comp (contDiff_const.sub contDiff_id)
  have hφc : HasCompactSupport φ := hkc.comp_homeomorph (Homeomorph.subLeft x)
  have hder (y : Vec d) : fderiv ℝ φ y (basisVec i) =
      -(fderiv ℝ k (x - y) (basisVec i)) := by
    have hh := ((hk1.differentiable one_ne_zero).differentiableAt.hasFDerivAt).comp y
      ((hasFDerivAt_const x y).sub (hasFDerivAt_id y))
    change HasFDerivAt φ _ y at hh
    rw [hh.fderiv]
    simp only [ContinuousLinearMap.comp_apply, Pi.sub_apply, id_eq, zero_sub,
      neg_apply, ContinuousLinearMap.id_apply, map_neg]
  have hw := w.hasWeakGradient i φ hφ hφc hs
  simp_rw [hder, mul_neg, integral_neg, neg_inj] at hw
  change fderiv ℝ (k ⋆[L, volume] v) x (basisVec i) = _
  rw [hd.fderiv, ← convolution_flip]
  have hvecInt : Integrable (fun y => ((L.precompL (Vec d)) (fderiv ℝ k (x - y))) (v y)) :=
    convolutionExistsAt_iff_integrable_swap.mp
      ((hkc.fderiv ℝ).convolutionExists_left (L.precompL (Vec d))
        (hk1.continuous_fderiv one_ne_zero) hv x)
  change (∫ y, (L.precompL (Vec d)) (fderiv ℝ k (x - y)) (v y)) (basisVec i) = _
  rw [ContinuousLinearMap.integral_apply hvecInt]
  simp only [ContinuousLinearMap.precompL_apply, L, ContinuousLinearMap.lsmul_apply, smul_eq_mul]
  have hv' : (fun y => fderiv ℝ k (x - y) (basisVec i) * v y) =
      Q.indicator (fun y => fderiv ℝ k (x - y) (basisVec i) * w.toFun y) := by
    funext y
    by_cases hy : y ∈ Q
    · simp only [v, Set.indicator_of_mem hy]
    · simp only [v, Set.indicator_of_notMem hy, mul_zero]
  rw [hv', integral_indicator hQ]
  simpa only [φ, mul_comm] using hw

/-- A shifted cutoff-scale mollifier is supported inside the cube three
levels above the cutoff whenever its center is in the cube two levels above. -/
theorem block_mollifier_buffered_support {d : ℕ} (m : ℤ)
    {ζ : Vec d → ℝ} (hs : tsupport ζ ⊆ {y | euclideanNorm y < (1 / 2 : ℝ)})
    {x : Vec d} (hx : x ∈ openCube (0 : Vec d) ((3 : ℝ) ^ (m + 2))) :
    tsupport (fun y => radialMollifier ζ m (x - y)) ⊆
      openCube (0 : Vec d) ((3 : ℝ) ^ (m + 3)) := by
  let r := (3 : ℝ) ^ m
  have hr : 0 < r := by dsimp only [r]; positivity
  have hx' : ‖x‖ < 9 * r / 2 := by
    rw [Classical.openCube_eq_supBall 0 (by positivity), Metric.mem_ball, dist_zero_right,
      zpow_add₀ (by norm_num : (3 : ℝ) ≠ 0)] at hx
    simpa only [show (3 : ℝ) ^ (2 : ℤ) = 9 by norm_num, mul_comm, r] using hx
  have hsupp : tsupport (fun y => radialMollifier ζ m (x - y)) ⊆ Metric.closedBall x (r / 2) := by
    refine closure_minimal ?_ Metric.isClosed_closedBall
    intro y hy
    have hζy : ζ (r⁻¹ • (x - y)) ≠ 0 := by
      intro h
      exact hy (show radialMollifier ζ m (x - y) = 0 by
        dsimp only [radialMollifier, r] at h ⊢
        rw [h, mul_zero])
    have hn := hs (subset_tsupport ζ hζy)
    change euclideanNorm (r⁻¹ • (x - y)) < _ at hn
    rw [euclideanNorm_smul, abs_of_nonneg (inv_nonneg.mpr hr.le), ← div_eq_inv_mul] at hn
    have hn' := (div_lt_iff₀ hr).mp hn
    rw [Metric.mem_closedBall, dist_comm y x, dist_eq_norm]
    refine ((HilbertVec.norm_le_norm_ofVec (x - y)).trans_lt ?_).le
    rw [← euclideanNorm_eq_norm_ofVec]
    simpa only [div_eq_mul_inv, one_mul, mul_comm] using hn'
  refine hsupp.trans ?_
  intro y hy
  rw [Metric.mem_closedBall] at hy
  have h := (dist_triangle y x 0).trans_lt
    (add_lt_add_of_le_of_lt hy (by rwa [dist_zero_right]))
  rw [Classical.openCube_eq_supBall 0 (by positivity), Metric.mem_ball,
    zpow_add₀ (by norm_num : (3 : ℝ) ≠ 0), show (3 : ℝ) ^ (3 : ℤ) = 27 by norm_num]
  change dist y 0 < r * 27 / 2
  linarith only [h, hr]

end SpontaneousStochasticity.Energy
