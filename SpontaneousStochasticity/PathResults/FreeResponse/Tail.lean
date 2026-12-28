module

public import SpontaneousStochasticity.PathResults.FreeResponse.Mass
import SpontaneousStochasticity.Sharp.Green.Duality
import SpontaneousStochasticity.Classical.CubeGeometry

/-! # Pointwise Gaussian control from a tail at twice the heat time -/

public section

namespace SpontaneousStochasticity.PathResults.FreeResponse

open Homogenization MarkovProcess MeasureTheory Set Gauss Viscous Sharp
open scoped ENNReal NNReal

noncomputable section

variable {d : ℕ} {γ : ℝ}

open Flip Spectrum

variable {l R u : ℝ}

@[expose] def tailFactor (d : ℕ) := (Real.sqrt (4 * Real.pi * 18))^d * Real.exp d

theorem tailFactor_pos (d : ℕ) : 0 < tailFactor d := by unfold tailFactor; positivity

theorem density_le_exp (hR : 1 ≤ R) (x : Vec d) :
    density (R^2) x ≤ Real.exp (-(euclideanNorm x ^ 2) / (4 * R^2)) := by
  rw [density_eq _ (by positivity)]
  apply mul_le_of_le_one_left (Real.exp_pos _).le
  apply pow_le_one₀ (by positivity)
  apply inv_le_one_of_one_le₀
  apply Real.one_le_sqrt.mpr
  exact one_le_mul_of_one_le_of_one_le (by linarith [Real.pi_gt_three]) (one_le_pow₀ hR)

theorem density_le_one (hR : 1 ≤ R) (x : Vec d) : density (R^2) x ≤ 1 :=
  (density_le_exp hR x).trans (Real.exp_le_one_iff.mpr
    (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity)))

private theorem density_shift (hR : R ∈ Icc (1 : ℝ) 3) (x y : Vec d)
    (hy : ∀ i, |y i - x i| ≤ 2) :
    density (R^2) x ≤ tailFactor d * density (2 * R^2) y := by
  have hr : 1 ≤ R := hR.1
  have hsq : euclideanNorm y ^ 2 ≤ 2 * euclideanNorm x ^ 2 + 8 * d := by
    simp only [euclideanNorm_sq, vecNormSq, vecDot, Finset.mul_sum]
    have h := Finset.sum_le_sum (s := Finset.univ) (fun i (_ : i ∈ Finset.univ) =>
      show y i * y i ≤ 2 * (x i * x i) + 8 by
        nlinarith [sq_nonneg (2*x i-y i), sq_le_sq' (abs_le.mp (hy i)).1 (abs_le.mp (hy i)).2])
    simpa [Finset.sum_add_distrib, mul_comm (d : ℝ)] using h
  have he : -(euclideanNorm x ^ 2) / (4 * R^2) ≤
      d + -(euclideanNorm y ^ 2) / (4 * (2 * R^2)) := by
    field_simp
    nlinarith [mul_le_mul_of_nonneg_left (one_le_pow₀ (n := 2) hr) (Nat.cast_nonneg (α := ℝ) d)]
  apply (density_le_exp hr x).trans
  rw [density_eq _ (by positivity), tailFactor, mul_mul_mul_comm, ← Real.exp_add]
  apply (Real.exp_le_exp.mpr he).trans
  apply le_mul_of_one_le_left (Real.exp_pos _).le
  rw [← mul_pow, ← div_eq_mul_inv]
  apply one_le_pow₀
  rw [one_le_div (by positivity)]
  apply Real.sqrt_le_sqrt
  exact mul_le_mul_of_nonneg_left (by nlinarith [hR.2]) (by positivity)

/-- Moving a unit cube outwards from a point beyond the inner ninth
converts the wider Gaussian tail into a pointwise bound. -/
theorem density_small (hR : R ∈ Icc (1 : ℝ) 3) (hl : 0 < l)
    (htail : SmallTail d R l γ) (x : Vec d) (hx : x ∉ openCube 0 (l/9)) :
    density (R^2) x ≤ tailFactor d * γ^4 := by
  let z : Vec d := fun i => x i + if 0 ≤ x i then 1 else -1
  let U := openCube z 1
  have hU (y : Vec d) (hy : y ∈ U) (i : Fin d) :
      |x i| ≤ |y i| ∧ |y i - x i| ≤ 2 := by
    have h := hy i (mem_univ i)
    change z i - 1/2 < y i ∧ y i < z i + 1/2 at h
    dsimp [z] at h
    split_ifs at h with hp
    · rw [abs_of_nonneg hp, abs_of_nonneg (show 0 ≤ y i by linarith), abs_le]
      constructor <;> [linarith; constructor <;> linarith]
    · rw [abs_of_neg (not_le.mp hp), abs_of_neg (show y i < 0 by linarith), abs_le]
      constructor <;> [linarith; constructor <;> linarith]
  have hs : U ⊆ (openCube (0 : Vec d) (l/9))ᶜ := by
    intro y hy h
    apply hx
    rw [cube_iff (by positivity)] at h ⊢
    exact lt_of_le_of_lt ((pi_norm_le_iff_of_nonneg (norm_nonneg y)).mpr
      (fun i => (hU y hy i).1.trans (norm_le_pi_norm y i))) h
  have : IsFiniteMeasure (volume.restrict U) := Green.finite_cube _ _
  have hr := hR.1
  have h : (∫ _ in U, density (R^2) x) ≤ ∫ y in U, tailFactor d * density (2*R^2) y :=
    integral_mono_ae (integrable_const _) ((density_integrable _).const_mul _).restrict
      (by
        filter_upwards [ae_restrict_mem (show MeasurableSet U by
          unfold U
          rw [Classical.openCube_eq_supBall _ zero_lt_one]
          exact Metric.isOpen_ball.measurableSet)] with y hy
        exact density_shift hR x y (fun i => (hU y hy i).2))
  rw [setIntegral_const, smul_eq_mul, show volume.real U = 1 from
    (Green.cube_size z zero_lt_one).trans (one_pow _), one_mul, integral_const_mul] at h
  exact h.trans (mul_le_mul_of_nonneg_left
    ((setIntegral_mono_set (density_integrable _).integrableOn
      (ae_of_all _ (density_nonneg _)) (ae_of_all _ fun _ => @hs _)).trans
        (htail.density_tail hl (by positivity) le_rfl)) (tailFactor_pos d).le)

/-- Bound an average by separate uniform estimates on small increments
and on the complement of the inner ninth. -/
theorem split_heat (htail : SmallTail d R l γ) (hl : 0 < l)
    (hu : 0 < u) (hu' : u ≤ 2*R^2) {F : Wave d} {B D : ℝ}
    (hB : 0 ≤ B) (hD : 0 ≤ D)
    (hi : Integrable F (heatLaw d u.toNNReal))
    (h : ∀ x ∈ openCube 0 (l/9), ‖F x‖ ≤ B) (h' : ∀ x, ‖F x‖ ≤ D) :
    ‖∫ x, F x ∂heatLaw d u.toNNReal‖ ≤ B + D * γ^4 := by
  have hm := cube_meas (d := d) (by positivity : 0 < l/9)
  rw [← integral_add_compl hm hi]
  apply (norm_add_le ..).trans
  exact add_le_add
    ((norm_setIntegral_le_of_norm_le_const (measure_lt_top _ _) h).trans
      (mul_le_of_le_one_right hB measureReal_le_one))
    ((norm_setIntegral_le_of_norm_le_const (measure_lt_top _ _) (fun x _ => h' x)).trans
      (mul_le_mul_of_nonneg_left (htail.real hu hu') hD))

end

end SpontaneousStochasticity.PathResults.FreeResponse
