module

public import SpontaneousStochasticity.UniformRates.Whitney.Geometry
import SpontaneousStochasticity.Classical.CubeGeometry

/-! # Counting the active lattice centers in a strip by disjoint cubes -/

public section

namespace SpontaneousStochasticity.UniformRates.Whitney

open Homogenization Interfaces.Dirmean MeasureTheory Set

variable {d : ℕ} {n : ℤ} {C : ℝ} {χ : Vec d → ℝ}

theorem cube_measurable (z : Vec d) {r : ℝ} (hr : 0 < r) : MeasurableSet (openCube z r) := by
  rw [Classical.openCube_eq_supBall z hr]
  exact Metric.isOpen_ball.measurableSet

private theorem cube_finite (z : Vec d) {r : ℝ} (hr : 0 < r) : volume (openCube z r) ≠ ⊤ := by
  rw [Classical.volume_openCube_side z hr]
  exact ENNReal.ofReal_ne_top

private theorem cube_real (z : Vec d) {r : ℝ} (hr : 0 < r) :
    volume.real (openCube z r) = r ^ d := by
  rw [Measure.real, Classical.volume_openCube_side z hr, ENNReal.toReal_ofReal (by positivity)]

/-- Bernoulli's inequality controls the loss of volume when the side
decreases by t. For t at least R the whole parent has an admissible volume. -/
private theorem strip_volume (hd : 1 ≤ d) {R t : ℝ} (hR : 0 < R) (ht : 0 < t) :
    volume.real (openCube (0 : Vec d) R \ openCube 0 (R - t)) ≤
      d * (t / R) * R ^ d := by
  by_cases h : 0 < R - t
  · rw [measureReal_sdiff (subcube (sub_le_self R ht.le) _) (cube_measurable _ h)
      (cube_finite _ hR), cube_real _ hR, cube_real _ h]
    have hr : t / R ≤ 1 := (div_le_one hR).mpr (by linarith only [h])
    have hb := one_add_mul_le_pow (by linarith only [hr] : -2 ≤ -(t / R)) d
    have hh := mul_le_mul_of_nonneg_right hb (pow_nonneg hR.le d)
    rw [← mul_pow, show (1 + -(t / R)) * R = R - t by field_simp; ring] at hh
    linarith only [hh]
  · refine (measureReal_mono sdiff_subset (cube_finite _ hR)).trans ?_
    rw [cube_real _ hR]
    exact le_mul_of_one_le_left (by positivity) (one_le_mul_of_one_le_of_one_le
      (by exact_mod_cast hd) ((one_le_div hR).mpr (by linarith only [h])))

private theorem central_volume (n : ℤ) (Z : Finset (Fin d → ℤ)) :
    volume.real (⋃ k ∈ Z, openCube (center n k) ((3 : ℝ) ^ (n-1))) =
      Z.card * ((3 : ℝ) ^ n / 3) ^ d := by
  have ha := zpow_pos (by norm_num : (0 : ℝ) < 3) (n - 1)
  rw [measureReal_biUnion_finset (central_disjoint n (Z : Set (Fin d → ℤ)))
    (fun _ _ => cube_measurable _ ha) (fun _ _ => cube_finite _ ha)]
  simp only [cube_real _ ha, Finset.sum_const, nsmul_eq_mul]
  rw [spacing]

private theorem count_finite_family (hd : 1 ≤ d) (M : ℕ+) (h : isDirichletCellBump n C χ)
    (Z : Finset (Fin d → ℤ)) (hZ : ∀ k ∈ Z, weight M n χ (center n k) ≠ 0) :
    (Z.card : ℝ) * ((3 : ℝ) ^ n) ^ d ≤
      (34 * d * (3 : ℝ) ^ d) * (3 : ℝ) ^ (n - ((M : ℕ) : ℤ)) * ((3 : ℝ) ^ (M : ℕ)) ^ d := by
  let R := (3 : ℝ) ^ (M : ℕ)
  let a := (3 : ℝ) ^ n
  have hR : 0 < R := by unfold R; positivity
  have ha : 0 < a := by unfold a; positivity
  have hs : (⋃ k ∈ Z, openCube (center n k) ((3 : ℝ) ^ (n-1))) ⊆
      openCube 0 R \ openCube 0 (R - 34 * a) := by
    refine iUnion₂_subset fun k hk => (subcube ?_ _).trans (active_strip h (hZ k hk))
    exact zpow_le_zpow_right₀ (by norm_num) (by omega)
  have hc := (measureReal_mono hs (measure_ne_top_of_subset sdiff_subset
    (cube_finite _ hR))).trans (strip_volume hd hR (by positivity))
  rw [central_volume] at hc
  rw [zpow_sub₀ (by norm_num : (3 : ℝ) ≠ 0), zpow_natCast]
  change (Z.card : ℝ) * a ^ d ≤ 34 * d * (3 : ℝ) ^ d * (a / R) * R ^ d
  calc
    _ = (Z.card : ℝ) * (a / 3) ^ d * 3 ^ d := by rw [mul_assoc, ← mul_pow]; ring_nf
    _ ≤ d * (34 * a / R) * R ^ d * 3 ^ d := mul_le_mul_of_nonneg_right hc (by positivity)
    _ = _ := by ring

/-- All active centers form a finite family. Its total cell volume costs
at most a dimensional constant times the relative width of the strip. -/
theorem active_centers (hd : 1 ≤ d) (M : ℕ+) (h : isDirichletCellBump n C χ) :
    ∃ Z : Finset (Fin d → ℤ),
      (∀ k, k ∈ Z ↔ weight M n χ (center n k) ≠ 0) ∧
      (Z.card : ℝ) * (volume (openCube (0 : Vec d) ((3 : ℝ) ^ n))).toReal ≤
        (34 * d * (3 : ℝ) ^ d) * (3 : ℝ) ^ (n - ((M : ℕ) : ℤ)) *
          (volume (openCube (0 : Vec d) ((3 : ℝ) ^ (M : ℕ)))).toReal := by
  classical
  let S := {k : Fin d → ℤ | weight M n χ (center n k) ≠ 0}
  have hf : S.Finite := by
    by_contra hi
    let B := (34 * d * (3 : ℝ) ^ d) * (3 : ℝ) ^ (n - ((M : ℕ) : ℤ)) *
      ((3 : ℝ) ^ (M : ℕ)) ^ d
    obtain ⟨N, hN⟩ := exists_nat_gt (B / ((3 : ℝ) ^ n) ^ d)
    obtain ⟨Z, hz, he⟩ := Set.Infinite.exists_subset_card_eq hi N
    have hb := count_finite_family hd M h Z (fun k hk => hz hk)
    rw [he] at hb
    exact (not_lt_of_ge hb) ((div_lt_iff₀ (by positivity)).mp hN)
  refine ⟨hf.toFinset, fun _ => hf.mem_toFinset, ?_⟩
  rw [← Measure.real, ← Measure.real, cube_real _ (by positivity), cube_real _ (by positivity)]
  exact count_finite_family hd M h _ (fun k hk => hf.mem_toFinset.mp hk)

end SpontaneousStochasticity.UniformRates.Whitney
