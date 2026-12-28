module

public import SpontaneousStochasticity.UniformRates.Interfaces.Whitney

/-! # Nested cutoffs at the faces of the parent cube -/

public section

namespace SpontaneousStochasticity.UniformRates.Whitney

open Homogenization Real Filter Set
open scoped Topology

variable {d : ℕ} (M : ℕ+) (n : ℤ) (x : Vec d)

theorem side_succ : (3 : ℝ) ^ (n + 1) = 3 * 3 ^ n := by
  rw [zpow_add₀ (by norm_num : (3 : ℝ) ≠ 0), zpow_one, mul_comm]

theorem face_nonneg : 0 ≤ faceCutoff M n x :=
  Finset.prod_nonneg fun _ _ => mul_nonneg (smoothTransition.nonneg _) (smoothTransition.nonneg _)

theorem face_le_one : faceCutoff M n x ≤ 1 :=
  Finset.prod_le_one₀
    (fun _ _ => mul_nonneg (smoothTransition.nonneg _) (smoothTransition.nonneg _))
    (fun _ _ => (mul_le_of_le_one_left (smoothTransition.nonneg _) (smoothTransition.le_one _)).trans
      (smoothTransition.le_one _))

private theorem margin {t : ℝ} (h : smoothTransition ((3 : ℝ) ^ (-n) * t - 4) ≠ 0) :
    4 * (3 : ℝ) ^ n < t := by
  rw [Ne, smoothTransition.zero_iff_nonpos, not_le, sub_pos, zpow_neg,
    lt_inv_mul_iff₀ (by positivity), mul_comm] at h
  exact h

/-- A nonzero cutoff leaves more than four cell lengths at every face. -/
theorem face_interior (h : faceCutoff M n x ≠ 0) (j : Fin d) :
    4 * (3 : ℝ) ^ n < 3 ^ (M : ℕ) / 2 - x j ∧
    4 * (3 : ℝ) ^ n < 3 ^ (M : ℕ) / 2 + x j := by
  unfold faceCutoff at h
  obtain ⟨hl, hr⟩ := mul_ne_zero_iff.mp (Finset.prod_ne_zero_iff.mp h j (Finset.mem_univ _))
  exact ⟨margin n hl, margin n hr⟩

private theorem plateau {t : ℝ} (h : 5 * (3 : ℝ) ^ n ≤ t) :
    smoothTransition ((3 : ℝ) ^ (-n) * t - 4) = 1 := by
  apply smoothTransition.one_of_one_le
  rw [le_sub_iff_add_le, zpow_neg, le_inv_mul_iff₀ (by positivity)]
  linarith only [h]

theorem face_eq_one (h : ∀ j, 5 * (3 : ℝ) ^ n ≤ 3 ^ (M : ℕ) / 2 - x j ∧
    5 * (3 : ℝ) ^ n ≤ 3 ^ (M : ℕ) / 2 + x j) : faceCutoff M n x = 1 :=
  Finset.prod_eq_one fun j _ => by rw [plateau n (h j).1, plateau n (h j).2, one_mul]

private theorem factor_le (t : ℝ) :
    smoothTransition ((3 : ℝ) ^ (-(n + 1)) * t - 4) ≤
      smoothTransition ((3 : ℝ) ^ (-n) * t - 4) := by
  rcases le_total 0 t with ht | ht
  · apply smoothTransition.monotone
    exact sub_le_sub (mul_le_mul_of_nonneg_right
      (zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 3) (by omega : -(n + 1) ≤ -n)) ht) le_rfl
  · rw [smoothTransition.zero_of_nonpos (sub_nonpos.mpr
      ((mul_nonpos_of_nonneg_of_nonpos (by positivity) ht).trans (by norm_num)))]
    exact smoothTransition.nonneg _

theorem face_nested : faceCutoff M (n + 1) x ≤ faceCutoff M n x :=
  Finset.prod_le_prod₀
    (fun _ _ => mul_nonneg (smoothTransition.nonneg _) (smoothTransition.nonneg _))
    (fun _ _ => mul_le_mul (factor_le n _) (factor_le n _) (smoothTransition.nonneg _)
      (smoothTransition.nonneg _))

theorem face_diff_bounds : faceCutoff M n x - faceCutoff M (n + 1) x ∈ Icc (0 : ℝ) 1 :=
  ⟨sub_nonneg.mpr (face_nested M n x),
    (sub_le_self _ (face_nonneg M _ x)).trans (face_le_one M n x)⟩

private theorem initial_zero [NeZero d] :
    faceCutoff M ((M : ℕ) - (1 : ℤ)) x = 0 := by
  by_contra h
  have hh := face_interior M _ x h 0
  rw [zpow_sub₀ (by norm_num : (3 : ℝ) ≠ 0), zpow_natCast, zpow_one] at hh
  linarith only [hh.1, hh.2, pow_pos (by norm_num : (0 : ℝ) < 3) (M : ℕ)]

/-- At each interior point all sufficiently fine cutoffs are one. -/
private theorem eventually_one (hx : x ∈ openCube 0 ((3 : ℝ) ^ (M : ℕ))) :
    ∀ᶠ i : ℕ in atTop, faceCutoff M ((M : ℕ) - (1 : ℤ) - i) x = 1 := by
  have ht : Tendsto (fun i : ℕ => 5 * (3 : ℝ) ^ ((M : ℕ) - (1 : ℤ) - i)) atTop (𝓝 0) := by
    have h := (tendsto_pow_atTop_nhds_zero_of_lt_one
      (by norm_num : (0 : ℝ) ≤ 3⁻¹) (by norm_num)).const_mul (5 * 3 ^ ((M : ℕ) - (1 : ℤ)))
    simpa only [zpow_sub₀ (by norm_num : (3 : ℝ) ≠ 0), zpow_natCast, div_eq_mul_inv,
      inv_pow, mul_assoc, mul_zero] using h
  refine (eventually_all.mpr fun j : Fin d => ?_).mono fun i hi => face_eq_one M _ x hi
  have hj := hx j (mem_univ _)
  change 0 - (3 : ℝ) ^ (M : ℕ) / 2 < x j ∧ x j < 0 + (3 : ℝ) ^ (M : ℕ) / 2 at hj
  exact (ht.eventually_le_const (by linarith only [hj.2])).and
    (ht.eventually_le_const (by linarith only [hj.1]))

/-- The nonnegative differences telescope to one throughout the open cube. -/
theorem face_series [NeZero d] (hx : x ∈ openCube 0 ((3 : ℝ) ^ (M : ℕ))) :
    let m (i : ℕ) := ((M : ℕ) : ℤ) - 2 - i
    HasSum (fun i => faceCutoff M (m i) x - faceCutoff M (m i + 1) x) 1 := by
  intro m
  rw [hasSum_iff_tendsto_nat_of_nonneg (fun i => (face_diff_bounds M (m i) x).1)]
  let f (i : ℕ) := faceCutoff M ((M : ℕ) - (1 : ℤ) - i) x
  have he (i : ℕ) :
      faceCutoff M (m i) x - faceCutoff M (m i + 1) x = f (i+1) - f i := by
    dsimp only [m, f]
    congr 2 <;> omega
  simp_rw [he, Finset.sum_range_sub]
  have h0 : f 0 = 0 := by simpa [f] using initial_zero M x
  simp only [h0, sub_zero]
  exact tendsto_const_nhds.congr' ((eventually_one M x hx).mono fun _ h => h.symm)

end SpontaneousStochasticity.UniformRates.Whitney
