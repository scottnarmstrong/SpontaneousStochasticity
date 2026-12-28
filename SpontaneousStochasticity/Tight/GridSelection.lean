module

public import SpontaneousStochasticity.Classical.Tightness
public import Algsuperdiff.StochasticProcess.Common.Regularity.Campanato.TriadicLattice
public import SpontaneousStochasticity.Statements.Defs.OpenCube
public import MarkovProcess.Path.ExitTimeShift
import SpontaneousStochasticity.Classical.CubeGeometry
import Mathlib.Algebra.Order.Round
import Mathlib.MeasureTheory.Function.Floor

/-! # The nearest spatial grid center and the pathwise time-grid witness -/

public section

namespace SpontaneousStochasticity.Tight

open Algsuperdiff.StochasticProcess.Common.Regularity.Campanato (triadicLattice)
open Homogenization MarkovProcess MeasureTheory Set
open scoped ENNReal NNReal

/-- Coordinate rounding to the lattice, with half-integer ties rounded up. -/
@[expose] noncomputable def tightGridCenter {d : ℕ} (m : ℤ) (y : Vec d) : Vec d :=
  fun i => (3 : ℝ) ^ (m - 2) * (round (y i / ((3 : ℝ) ^ (m - 2))) : ℝ)

theorem tightGridCenter_measurable {d : ℕ} (m : ℤ) : Measurable (tightGridCenter (d := d) m) := by
  apply Measurable.of_eval
  intro i
  have he : Measurable (fun y : Vec d => y i / ((3 : ℝ) ^ (m - 2)) + 1 / 2) :=
    ((measurable_pi_apply i).div_const _).add_const _
  have hfloor : Measurable (fun y : Vec d => (⌊y i / ((3 : ℝ) ^ (m - 2)) + 1 / 2⌋ : ℝ)) :=
    (measurable_of_countable (Int.cast : ℤ → ℝ)).comp (Int.measurable_floor.comp he)
  simpa only [tightGridCenter, round_eq] using hfloor.const_mul ((3 : ℝ) ^ (m - 2))

private theorem tight_grid_coordinate_dist {d : ℕ} (m : ℤ) (y : Vec d) (i : Fin d) :
    dist (y i) (tightGridCenter m y i) ≤ (3 : ℝ) ^ (m - 2) / 2 := by
  let s : ℝ := (3 : ℝ) ^ (m - 2)
  have hs : 0 < s := by dsimp [s]; positivity
  have he : y i - tightGridCenter m y i = s * (y i / s - (round (y i / s) : ℝ)) := by
    change y i - s * _ = s * _
    rw [mul_sub, mul_div_cancel₀ _ hs.ne']
  rw [Real.dist_eq, he, abs_mul, abs_of_pos hs]
  calc
    _ ≤ s * (1 / 2) := mul_le_mul_of_nonneg_left (abs_sub_round (y i / s)) hs.le
    _ = _ := by change s * (1 / 2) = s / 2; ring

/-- The selected center is nearest in sup distance among all lattice points. -/
theorem tight_grid_center_nearest {d : ℕ} (m : ℤ) (y : Vec d) :
    ∀ z ∈ triadicLattice (d := d) ((3 : ℝ) ^ (m - 2)),
      dist y (tightGridCenter m y) ≤ dist y z := by
  intro z hz
  rw [dist_pi_le_iff dist_nonneg]
  intro i
  obtain ⟨k, hk⟩ := hz i
  let s : ℝ := (3 : ℝ) ^ (m - 2)
  have hs : 0 < s := by dsimp [s]; positivity
  have hd (k : ℤ) : |y i - s * (k : ℝ)| = s * |y i / s - (k : ℝ)| := by
    rw [← abs_of_pos hs, ← abs_mul, abs_of_pos hs, mul_sub, mul_div_cancel₀ _ hs.ne']
  calc
    dist (y i) (tightGridCenter m y i) ≤ dist (y i) (z i) := by
      rw [Real.dist_eq, Real.dist_eq, hk]
      change |y i - s * (round (y i / s) : ℝ)| ≤ |y i - s * (k : ℝ)|
      rw [hd, hd]
      exact mul_le_mul_of_nonneg_left (round_le _ _) hs.le
    _ ≤ dist y z := dist_le_pi_dist y z i

/-- The grid covers the large cube by the inner cubes of its selected centers. -/
theorem tight_grid_center_mem {d : ℕ} (m R : ℤ) (hmR : m ≤ R) {y : Vec d}
    (hy : y ∈ openCube 0 ((3 : ℝ) ^ R)) :
    tightGridCenter m y ∈ triadicLattice (d := d) ((3 : ℝ) ^ (m - 2)) ∩
      openCube 0 ((3 : ℝ) ^ (R + 1)) ∧
    y ∈ openCube (tightGridCenter m y) ((3 : ℝ) ^ (m - 1)) := by
  have hdist : dist y (tightGridCenter m y) ≤ (3 : ℝ) ^ (m - 2) / 2 :=
    (dist_pi_le_iff (by positivity)).mpr (tight_grid_coordinate_dist m y)
  have hs : (3 : ℝ) ^ (m - 2) ≤ (3 : ℝ) ^ R :=
    zpow_le_zpow_right₀ (by norm_num) (by omega)
  refine ⟨⟨fun i => ⟨round (y i / ((3 : ℝ) ^ (m - 2))), rfl⟩, ?_⟩, ?_⟩
  · rw [SpontaneousStochasticity.Classical.openCube_eq_supBall _ (by positivity),
      Metric.mem_ball] at hy ⊢
    rw [zpow_add_one₀ (by norm_num : (3 : ℝ) ≠ 0)]
    have h := dist_triangle (tightGridCenter m y) y 0
    rw [dist_comm (tightGridCenter m y) y] at h
    linarith only [h, hy, hdist, hs, show (0 : ℝ) < (3 : ℝ) ^ R by positivity]
  · rw [SpontaneousStochasticity.Classical.openCube_eq_supBall _ (by positivity), Metric.mem_ball]
    exact hdist.trans_lt (div_lt_div_of_pos_right
      (zpow_lt_zpow_right₀ (by norm_num) (by omega)) (by norm_num))

/-- The Euclidean diameter bound for a cube of side length `r`. -/
theorem tight_euclideanDist_le_cube_side {d : ℕ} {u v z : Vec d} {r : ℝ} (hr : 0 < r)
    (hu : u ∈ openCube z r) (hv : v ∈ openCube z r) :
    euclideanDist u v ≤ Real.sqrt d * r := by
  unfold euclideanDist euclideanNorm
  rw [show Real.sqrt d * r = Real.sqrt ((d : ℝ) * r ^ 2) by
    rw [Real.sqrt_mul (Nat.cast_nonneg d), Real.sqrt_sq hr.le]]
  apply Real.sqrt_le_sqrt
  unfold vecNormSq vecDot
  calc
    _ ≤ ∑ _i : Fin d, r ^ 2 := by
      refine Finset.sum_le_sum fun i _ => ?_
      have hui := hu i (mem_univ i)
      have hvi := hv i (mem_univ i)
      change (u i - v i) * (u i - v i) ≤ r ^ 2
      have h : |u i - v i| ≤ r := abs_le.mpr
        ⟨by linarith only [hui.1, hvi.2], by linarith only [hui.2, hvi.1]⟩
      have hh := pow_le_pow_left₀ (abs_nonneg _) h 2
      rw [sq_abs, pow_two (u i - v i)] at hh
      exact hh
    _ = _ := by simp

/-- A path whose modulus exceeds `eta` either leaves the large cube by `T`,
or exits the selected small cube within two time steps at some grid time. -/
theorem tight_grid_exit_witness {d : ℕ} (m R : ℤ) (hmR : m ≤ R)
    {T δ : ℝ≥0} (hδ : 0 < δ) {eta : ℝ} (heta : Real.sqrt d * (3 : ℝ) ^ m < eta)
    (w : ContinuousPath (Vec d))
    (hmod : eta < SpontaneousStochasticity.Classical.pathModulus w T δ)
    (hstay : (T : ℝ≥0∞) < ContinuousPath.exitTime (openCube 0 ((3 : ℝ) ^ R)) w) :
    ∃ i : Fin (⌊(T : ℝ) / (δ : ℝ)⌋₊ + 1),
      let a : ℝ≥0 := (i.val : ℝ≥0) * δ
      let z := tightGridCenter m (w a)
      w a ∈ openCube 0 ((3 : ℝ) ^ R) ∧
      z ∈ triadicLattice (d := d) ((3 : ℝ) ^ (m - 2)) ∩ openCube 0 ((3 : ℝ) ^ (R + 1)) ∧
      ContinuousPath.exitTime (openCube z ((3 : ℝ) ^ m)) (ContinuousPath.shift a w) ≤
        ((2 * δ : ℝ≥0) : ℝ≥0∞) := by
  have hnonempty : {r | ∃ s t : ℝ≥0, s ≤ t ∧ t ≤ T ∧ t - s ≤ δ ∧ r = euclideanDist (w t) (w s)}.Nonempty :=
    ⟨0, 0, 0, le_rfl, zero_le, by simp, (euclideanDist_self _).symm⟩
  obtain ⟨s, t, hst, ht, hts, hη⟩ :
      ∃ s t : ℝ≥0, s ≤ t ∧ t ≤ T ∧ t - s ≤ δ ∧ eta < euclideanDist (w t) (w s) := by
    by_contra h
    apply (not_lt_of_ge (csSup_le hnonempty ?_)) hmod
    rintro r ⟨s, t, hst, ht, hts, rfl⟩
    exact le_of_not_gt fun hη => h ⟨s, t, hst, ht, hts, hη⟩
  let i := ⌊(s : ℝ) / (δ : ℝ)⌋₊
  have hi : i ≤ ⌊(T : ℝ) / (δ : ℝ)⌋₊ :=
    Nat.floor_le_floor (div_le_div_of_nonneg_right (hst.trans ht) δ.2)
  let a : ℝ≥0 := (i : ℝ≥0) * δ
  have hδr : (0 : ℝ) < (δ : ℝ) := hδ
  have has : a ≤ s := (le_div_iff₀ hδr).mp (Nat.floor_le (by positivity))
  have hsnext : (s : ℝ) < (a : ℝ) + (δ : ℝ) := by
    have h := (div_lt_iff₀ hδr).mp (Nat.lt_floor_add_one ((s : ℝ) / (δ : ℝ)))
    rwa [add_mul, one_mul] at h
  have htend : t ≤ a + 2 * δ := by
    have ht' := (tsub_le_iff_right.mp hts : t ≤ δ + s)
    exact_mod_cast (show (t : ℝ) ≤ (a : ℝ) + 2 * (δ : ℝ) by
      linarith only [show (t : ℝ) ≤ (δ : ℝ) + (s : ℝ) from ht', hsnext])
  have haR : w a ∈ openCube 0 ((3 : ℝ) ^ R) := by
    by_contra h
    have hex := ContinuousPath.exitTime_le_of_notMem _ w a h
    exact (not_le_of_gt hstay) (hex.trans (ENNReal.coe_le_coe.mpr (has.trans (hst.trans ht))))
  let z := tightGridCenter m (w a)
  refine ⟨⟨i, Nat.lt_succ_of_le hi⟩, haR, (tight_grid_center_mem m R hmR haR).1, ?_⟩
  have hout : ∃ q : ℝ≥0, a ≤ q ∧ q ≤ a + 2 * δ ∧ w q ∉ openCube z ((3 : ℝ) ^ m) := by
    by_cases hs : w s ∈ openCube z ((3 : ℝ) ^ m)
    · refine ⟨t, has.trans hst, htend, fun htQ => ?_⟩
      exact (not_lt_of_ge (tight_euclideanDist_le_cube_side (by positivity) htQ hs))
        (heta.trans hη)
    · exact ⟨s, has, hst.trans htend, hs⟩
  obtain ⟨q, haq, hq, hout⟩ := hout
  have hshift : (ContinuousPath.shift a w) (q - a) ∉ openCube z ((3 : ℝ) ^ m) := by
    simpa only [ContinuousPath.shift_apply, add_comm a, tsub_add_cancel_of_le haq] using hout
  exact (ContinuousPath.exitTime_le_of_notMem _ _ _ hshift).trans
    (ENNReal.coe_le_coe.mpr (tsub_le_iff_right.mpr (by simpa only [add_comm a] using hq)))

end SpontaneousStochasticity.Tight
