module

public import SpontaneousStochasticity.BlockExpansion.Variation.Moments
import SpontaneousStochasticity.Classical.CubeGeometry
import SpontaneousStochasticity.Blocks.LipschitzGauge
import Algsuperdiff.Section5.Support.ShellPerturbation

/-! # Control of the increment and its spatial differences -/

@[expose] public section

namespace SpontaneousStochasticity.BlockExpansion.Variation

open MeasureTheory Homogenization Grad Pairing Interfaces.Common Interfaces.Blocksetup
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section4.Support
open scoped ENNReal Matrix.Norms.Elementwise

variable {d : ℕ} {γ cstar : ℝ} {P : ProbabilityMeasure (ShellSequence d)}
  {hP : ShellLaw d γ cstar P}

open Book.Ch02 Algsuperdiff.Section5.Support

theorem cube_ball (z : Vec d) (m : ℤ) :
    cube z m = Metric.ball z ((3 : ℝ)^m / 2) :=
  Classical.openCube_eq_supBall z (by positivity)

theorem cube_open (z : Vec d) (m : ℤ) : IsOpen (cube z m) := by
  rw [cube_ball]
  exact Metric.isOpen_ball

theorem center (z : Vec d) (m : ℤ) : z ∈ cube z m := by
  rw [cube_ball]
  exact Metric.mem_ball_self (by positivity)

theorem cube_mono (z : Vec d) {m n : ℤ} (h : m ≤ n) : cube z m ⊆ cube z n := by
  rw [cube_ball, cube_ball]
  exact Metric.ball_subset_ball
    (div_le_div_of_nonneg_right (zpow_le_zpow_right₀ (by norm_num) h) (by norm_num))

theorem closure_sub (z : Vec d) {m n : ℤ} (h : m < n) :
    closure (cube z m) ⊆ cube z n := by
  rw [cube_ball, cube_ball]
  exact Metric.closure_ball_subset_closedBall.trans (Metric.closedBall_subset_ball
    (div_lt_div_of_pos_right (zpow_lt_zpow_right₀ (by norm_num) h) (by norm_num)))

theorem cube_volume (z : Vec d) (m : ℤ) :
    volume (cube z m) = ENNReal.ofReal (((3 : ℝ)^m)^d) :=
  Classical.volume_openCube_side z (by positivity)

theorem cube_finite (z : Vec d) (m : ℤ) : IsFiniteMeasure (volume.restrict (cube z m)) :=
  isFiniteMeasure_restrict.mpr (by rw [cube_volume]; exact ENNReal.ofReal_ne_top)

theorem pointwise_le {U : Set (Vec d)} (hU : IsOpen U) {f : Vec d → ℝ}
    (hf : Continuous f) {x : Vec d} (hx : x ∈ U) :
    ENNReal.ofReal (f x) ≤ eLpNorm f ∞ (volume.restrict U) := by
  let A := eLpNorm f ∞ (volume.restrict U)
  by_cases ha : A = ∞
  · exact le_top.trans_eq ha.symm
  have he : (fun y => min (f y) A.toReal) =ᵐ[volume.restrict U] f := by
    filter_upwards [ae_le_eLpNormEssSup (f := f) (μ := volume.restrict U)] with y hy
    rw [← eLpNorm_exponent_top hf.aestronglyMeasurable] at hy
    exact min_eq_left ((le_abs_self _).trans (by
      simpa only [Real.norm_eq_abs, toReal_enorm] using ENNReal.toReal_mono ha hy))
  have hl := Measure.eqOn_open_of_ae_eq he hU (hf.min continuous_const).continuousOn
    hf.continuousOn hx
  exact (ENNReal.ofReal_le_ofReal (min_eq_left_iff.mp hl)).trans_eq (ENNReal.ofReal_toReal ha)

variable (b : Expansion hP)

theorem H_smooth (ω : ShellSequence d) : ContDiff ℝ 2 (b.H ω) := by
  unfold Expansion.H increment
  rw [Blocks.normalizedUpperBlock_eq_shellField P hP b.ν b.m b.h 0 ω]
  exact ShellField.contDiff_two _

theorem H_skew (ω : ShellSequence d) (x : Vec d) :
    (b.H ω x).transpose = -b.H ω x := by
  unfold Expansion.H increment
  rw [Blocks.normalizedUpperBlock_eq_shellField P hP b.ν b.m b.h 0 ω]
  exact ShellField.skew _ _

noncomputable abbrev supH (ω : ShellSequence d) :=
  eLpNorm (fun x => matrixOperatorNorm (b.H ω x)) ∞ (volume.restrict (b.Q 5))

noncomputable abbrev gauge := derivativeSize hP b.ν b.m b.h (b.Q 5)

theorem H_mul (ω : ShellSequence d) (v : Vec d) :
    ‖HilbertVec.ofVec (matVecMul (b.H ω 0) v)‖ₑ ≤ supH b ω * ‖HilbertVec.ofVec v‖ₑ := by
  have hh : ENNReal.ofReal (matrixOperatorNorm (b.H ω 0)) ≤ supH b ω :=
    pointwise_le (cube_open _ _) (ShellField.continuous_matrixOperatorNorm.comp
      (H_smooth b ω).continuous) (center _ _)
  rw [← ofReal_norm, ← ofReal_norm]
  exact (ENNReal.ofReal_le_ofReal (vecNorm_matVecMul_le_matrixOperatorNorm_mul_vecNorm
    (b.H ω 0) v)).trans (by
      rw [ENNReal.ofReal_mul (matrixOperatorNorm_nonneg _)]
      exact mul_le_mul_left hh _)

theorem derivative_le (ω : ShellSequence d) {V : Set (Vec d)} (hv : V ⊆ b.Q 5) :
    ENNReal.ofReal ((3 : ℝ)^b.m) * eLpNorm (fun x =>
      ShellField.matrixDerivativeNorm (fderiv ℝ (b.H ω) x)) ∞ (volume.restrict V) ≤
      gauge b ω := by
  unfold gauge derivativeSize forcingHolderGauge
  rw [inv_one, ENNReal.ofReal_one, one_mul]
  exact le_add_right (mul_le_mul_right (eLpNorm_mono_measure _ (Measure.restrict_mono hv le_rfl)) _)

private theorem matrix_bound (A : Mat d) : matrixOperatorNorm A ≤ (d : ℝ)^2 * ‖A‖ := by
  refine (matrixOperatorNorm_le_matrixFrobeniusNorm A).trans
    ((matrixFrobeniusNorm_le_sum_abs_entries A).trans ?_)
  calc
    _ ≤ ∑ _i : Fin d, ∑ _j : Fin d, ‖A‖ := by
      exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
        (norm_le_pi_norm (A i) j).trans (norm_le_pi_norm A i)
    _ = _ := by simp [pow_two, mul_assoc]

noncomputable abbrev shiftCost (d : ℕ) := (d : ℝ)^2 * d * 3^4

/-- The derivative weighted at the base scale controls increments throughout
the cube four scales above it. -/
theorem H_difference (ω : ShellSequence d) {x : Vec d} (hx : x ∈ b.Q 4)
    (ht : gauge b ω < ∞) :
    ‖HilbertVec.ofVec (matVecMul (b.H ω x - b.H ω 0) b.e)‖ₑ ≤
      ENNReal.ofReal (shiftCost d) * gauge b ω := by
  let H := b.H ω
  let L := eLpNorm (fun y => ShellField.matrixDerivativeNorm (fderiv ℝ H y)) ∞
    (volume.restrict (b.Q 5))
  have hl : ENNReal.ofReal ((3 : ℝ)^b.m) * L ≤ gauge b ω :=
    derivative_le b ω (Set.Subset.refl _)
  have hL : L ≠ ∞ := by
    intro he
    rw [he, ENNReal.mul_top (ENNReal.ofReal_pos.mpr (by positivity)).ne'] at hl
    exact ht.not_ge hl
  have hd (y : Vec d) (hy : y ∈ b.Q 5) :
      ‖fderiv ℝ H y‖ ≤ (d : ℝ) * L.toReal := by
    refine (norm_le_dim_mul_matrixDerivativeNorm _).trans
      (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
    have hj : ENNReal.ofReal (ShellField.matrixDerivativeNorm (fderiv ℝ H y)) ≤ L :=
      pointwise_le (cube_open _ _) (ShellField.matrixDerivativeNorm_continuous.comp
        ((H_smooth b ω).continuous_fderiv (by norm_num))) hy
    simpa only [ENNReal.toReal_ofReal (ShellField.matrixDerivativeNorm_nonneg _)]
      using ENNReal.toReal_mono hL hj
  have hc : Convex ℝ (b.Q 5) := by
    rw [Expansion.Q, cube_ball]
    exact convex_ball _ _
  have hx5 : x ∈ b.Q 5 := cube_mono 0 (by omega : b.m + 4 ≤ b.m + 5) hx
  have hh := hc.norm_image_sub_le_of_norm_hasFDerivWithin_le
    (fun y _ => ((H_smooth b ω).differentiable (by norm_num) y).hasFDerivAt.hasFDerivWithinAt)
    hd (center 0 _) hx5
  have hx' : ‖x - 0‖ ≤ (3 : ℝ)^b.m * 3^4 := by
    rw [Expansion.Q, cube_ball, Metric.mem_ball, dist_eq_norm, zpow_add₀ (by norm_num),
      zpow_ofNat] at hx
    exact hx.le.trans (half_le_self (by positivity))
  rw [← ofReal_norm]
  have hev := vecNorm_matVecMul_le_matrixOperatorNorm_mul_vecNorm (H x - H 0) b.e
  rw [b.unit, mul_one] at hev
  refine (ENNReal.ofReal_le_ofReal (hev.trans (matrix_bound _))).trans ?_
  calc
    _ ≤ ENNReal.ofReal ((d : ℝ)^2 * (d * L.toReal * ((3 : ℝ)^b.m * 3^4))) :=
      ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
        (hh.trans (mul_le_mul_of_nonneg_left hx' (by positivity))) (by positivity))
    _ = ENNReal.ofReal (shiftCost d) * (ENNReal.ofReal ((3 : ℝ)^b.m) * L) := by
      rw [show (d : ℝ)^2 * (d * L.toReal * ((3 : ℝ)^b.m * 3^4)) =
        shiftCost d * ((3 : ℝ)^b.m * L.toReal) by unfold shiftCost; ring,
        ENNReal.ofReal_mul (by unfold shiftCost; positivity), ENNReal.ofReal_mul (show 0 ≤ (3 : ℝ)^b.m by positivity),
        ENNReal.ofReal_toReal hL]
    _ ≤ _ := mul_le_mul_right hl _

end SpontaneousStochasticity.BlockExpansion.Variation
