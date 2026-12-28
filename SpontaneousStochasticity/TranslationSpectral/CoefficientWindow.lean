module

public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Group.Measure
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Function.LpSpace.Indicator
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! # Windowed orbits of a unitary representation

A single fixed L² window suffices if the orbit is sampled at a growing spatial
scale. The autocorrelation of the window then tends to its squared L² norm.
-/

public section

namespace SpontaneousStochasticity.TranslationSpectral

open MeasureTheory Set Filter
open scoped ENNReal Topology ComplexInnerProductSpace

variable {E H : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H]

private noncomputable def coefficientWindow (x : E) : ℝ := max (1 - ‖x‖) 0

omit [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] in
private theorem continuous_coefficientWindow : Continuous (coefficientWindow : E → ℝ) :=
  (continuous_const.sub continuous_norm).max continuous_const

omit [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] in
private theorem coefficientWindow_nonneg (x : E) : 0 ≤ coefficientWindow x := le_max_right _ _

omit [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] in
private theorem coefficientWindow_le_one (x : E) : coefficientWindow x ≤ 1 :=
  max_le (sub_le_self _ (norm_nonneg _)) zero_le_one

omit [MeasurableSpace E] [BorelSpace E] in
private theorem hasCompactSupport_coefficientWindow :
    HasCompactSupport (coefficientWindow : E → ℝ) := by
  apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : E) 1)
  intro x hx
  by_contra hn
  have hn' : 1 < ‖x‖ := by simpa only [Metric.mem_closedBall, dist_zero_right, not_le] using hn
  exact hx (max_eq_right (sub_nonpos.mpr hn'.le))

/-- The window autocorrelation at displacement `t`. -/
noncomputable def coefficientWindowOverlap (t : E) : ℝ :=
  ∫ x, coefficientWindow x * coefficientWindow (x + t)

/-- The squared L² norm of the window is positive. -/
theorem coefficientWindowOverlap_zero_pos : 0 < coefficientWindowOverlap (0 : E) := by
  unfold coefficientWindowOverlap
  simp only [add_zero]
  apply Continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero (x := (0 : E))
    (continuous_coefficientWindow.mul continuous_coefficientWindow)
    hasCompactSupport_coefficientWindow.mul_right
    (fun x => mul_nonneg (coefficientWindow_nonneg x) (coefficientWindow_nonneg x))
  norm_num [coefficientWindow]

/-- The window autocorrelation is continuous. -/
theorem continuous_coefficientWindowOverlap :
    Continuous (coefficientWindowOverlap : E → ℝ) := by
  apply continuous_iff_continuousAt.2
  intro t
  unfold coefficientWindowOverlap
  apply tendsto_integral_filter_of_dominated_convergence coefficientWindow
  · exact .of_forall fun s =>
      (continuous_coefficientWindow.mul
        (continuous_coefficientWindow.comp (continuous_id.add continuous_const))).aestronglyMeasurable
  · exact .of_forall fun s => ae_of_all _ fun x => by
      rw [Real.norm_eq_abs, abs_of_nonneg
        (mul_nonneg (coefficientWindow_nonneg x) (coefficientWindow_nonneg _))]
      exact mul_le_of_le_one_right (coefficientWindow_nonneg x) (coefficientWindow_le_one _)
  · exact continuous_coefficientWindow.integrable_of_hasCompactSupport
      hasCompactSupport_coefficientWindow
  · exact ae_of_all _ fun x =>
      ((continuous_coefficientWindow.comp (continuous_const.add continuous_id)).const_mul _).tendsto t

variable (U : E → H ≃ₗᵢ[ℂ] H)

private theorem memLp_coefficientWindowOrbit (f : H)
    (hcont : Continuous fun x => U x f) (a : ℝ) :
    MemLp (fun x => coefficientWindow x • U (a • x) f) 2 volume := by
  refine hasCompactSupport_coefficientWindow.smul_right.memLp_of_bound
    ((continuous_coefficientWindow.smul (hcont.comp
      (continuous_id.const_smul a))).aestronglyMeasurable) ‖f‖ (ae_of_all _ fun x => ?_)
  change ‖coefficientWindow x • U (a • x) f‖ ≤ ‖f‖
  rw [norm_smul, (U (a • x)).norm_map, Real.norm_eq_abs,
    abs_of_nonneg (coefficientWindow_nonneg x)]
  exact mul_le_of_le_one_left (norm_nonneg f) (coefficientWindow_le_one x)

/-- A windowed unitary orbit, sampled at spatial scale `a`. -/
noncomputable def coefficientWindowOrbit (f : H) (hcont : Continuous fun x => U x f) (a : ℝ) :
    Lp (α := E) H 2 volume :=
  (memLp_coefficientWindowOrbit U f hcont a).toLp _

/-- Autocorrelation of a windowed orbit factors into the window overlap and the
coefficient of the unitary action. -/
theorem inner_coefficientWindowOrbit_translate
    (hadd : ∀ x y v, U (x + y) v = U x (U y v)) (f : H)
    (hcont : Continuous fun x => U x f) (a : ℝ) (t : E) :
    ⟪coefficientWindowOrbit U f hcont a,
      Lp.compMeasurePreserving (fun x => x + t) (measurePreserving_add_right volume t)
        (coefficientWindowOrbit U f hcont a)⟫ =
      (coefficientWindowOverlap t : ℂ) * ⟪f, U (a • t) f⟫ := by
  let v := coefficientWindowOrbit U f hcont a
  let ht := measurePreserving_add_right volume t
  have hv : (v : E → H) =ᵐ[volume] fun x => coefficientWindow x • U (a • x) f :=
    (memLp_coefficientWindowOrbit U f hcont a).coeFn_toLp
  have hv' := (Lp.coeFn_compMeasurePreserving v ht).trans (ht.quasiMeasurePreserving.ae_eq_comp hv)
  change ⟪v, Lp.compMeasurePreserving _ ht v⟫ = _
  rw [L2.inner_def, coefficientWindowOverlap, ← integral_complex_ofReal, ← integral_mul_const]
  apply integral_congr_ae
  filter_upwards [hv, hv'] with x hx hx'
  rw [hx, hx']
  simp only [Function.comp_apply, smul_add, hadd, Complex.ofReal_mul]
  rw [RCLike.real_smul_eq_coe_smul (K := ℂ) (coefficientWindow x) (U (a • x) f),
    RCLike.real_smul_eq_coe_smul (K := ℂ) (coefficientWindow (x + t)) (U (a • x) (U (a • t) f)),
    inner_smul_real_left, inner_smul_real_right, LinearIsometryEquiv.inner_map_map]
  simp only [Complex.real_smul]
  ring

end SpontaneousStochasticity.TranslationSpectral
