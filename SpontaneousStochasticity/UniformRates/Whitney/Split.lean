module

public import SpontaneousStochasticity.UniformRates.Whitney.Count
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! # Splitting an integrable density over the lattice and the boundary layers -/

public section

namespace SpontaneousStochasticity.UniformRates.Whitney

open Homogenization Interfaces.Dirmean MeasureTheory Set

variable {d : ℕ} {M : ℕ+} {n : ℤ} {C : ℝ} {χ : Vec d → ℝ} {Z : Finset (Fin d → ℤ)}

/-- In a single layer the finite sum equals the full face difference. -/
theorem sum_weight (h : isDirichletCellBump n C χ)
    (hZ : ∀ k, k ∈ Z ↔ weight M n χ (center n k) ≠ 0) (x : Vec d) :
    ∑ k ∈ Z, weight M n χ (center n k) x = layer M n x := by
  have ht : ∑' k : Fin d → ℤ, χ (x - center n k) = 1 := h.2.2.2.2.1 x
  have hs : ∑' k : Fin d → ℤ, weight M n χ (center n k) x = layer M n x := by
    unfold weight
    rw [tsum_mul_left, ht, mul_one]
  rw [← hs]
  symm
  apply tsum_eq_sum
  intro k hk
  have he := not_ne_iff.mp (mt (hZ k).mpr hk)
  exact congrFun he x

private theorem restrict_weight {z : Vec d} (h : isDirichletCellBump n C χ)
    (hw : weight M n χ z ≠ 0) (w : Vec d → ℝ) :
    (∫ x in openCube z ((3 : ℝ) ^ n), weight M n χ z x * w x) =
    ∫ x in openCube 0 ((3 : ℝ) ^ (M : ℕ)), weight M n χ z x * w x := by
  have hs : openCube z ((3 : ℝ) ^ n) ⊆ openCube 0 ((3 : ℝ) ^ (M : ℕ)) :=
    (subcube (zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 3) (by omega : n ≤ n+1)) z).trans
      ((active_strip h hw).trans sdiff_subset)
  have he : ∀ x ∉ openCube z ((3 : ℝ) ^ n), weight M n χ z x * w x = 0 := by
    intro x hx
    apply mul_eq_zero_of_left
    by_contra hn
    exact hx (weight_support h M z (subset_tsupport _ hn))
  exact (setIntegral_eq_integral_of_forall_compl_eq_zero he).trans
    (setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => he x (mt (@hs x) hx))).symm

/-- Each layer integral is a finite sum of integrals over the individual cells. -/
theorem sum_integral_weight (h : isDirichletCellBump n C χ)
    (hZ : ∀ k, k ∈ Z ↔ weight M n χ (center n k) ≠ 0)
    {w : Vec d → ℝ} (hw : IntegrableOn w (openCube 0 ((3 : ℝ) ^ (M : ℕ)))) :
    (∑ k ∈ Z, ∫ x in openCube (center n k) ((3 : ℝ) ^ n), weight M n χ (center n k) x * w x) =
      ∫ x in openCube 0 ((3 : ℝ) ^ (M : ℕ)), layer M n x * w x := by
  let Q := openCube (0 : Vec d) ((3 : ℝ) ^ (M : ℕ))
  let f (k : Fin d → ℤ) (x : Vec d) := weight M n χ (center n k) x * w x
  have hi (k : Fin d → ℤ) : Integrable (f k) (volume.restrict Q) := by
    obtain ⟨B, hB⟩ := (weight_compact h M (center n k)).exists_bound_of_continuous
      (weight_smooth h M _).continuous
    exact Integrable.bdd_mul hw (weight_smooth h M _).continuous.aestronglyMeasurable
      (Filter.Eventually.of_forall hB)
  calc
    _ = ∑ k ∈ Z, ∫ x in Q, f k x := Finset.sum_congr rfl fun k hk =>
      restrict_weight h ((hZ k).mp hk) w
    _ = ∫ x in Q, ∑ k ∈ Z, f k x := (integral_finsetSum Z (fun k _ => hi k)).symm
    _ = _ := by simp_rw [f, ← Finset.sum_mul, sum_weight h hZ]; rfl

/-- The nonnegative series for the layers also splits every integrable signed
density. Multiplying the layers by its absolute value gives the majorant. -/
theorem integral_layers [NeZero d] {w : Vec d → ℝ}
    (hw : IntegrableOn w (openCube 0 ((3 : ℝ) ^ (M : ℕ)))) :
    let Q := openCube (0 : Vec d) ((3 : ℝ) ^ (M : ℕ))
    let m (i : ℕ) := ((M : ℕ) : ℤ) - 2 - i
    HasSum (fun i => ∫ x in Q, layer M (m i) x * w x) (∫ x in Q, w x) := by
  intro Q m
  have hQ : ∀ᵐ x ∂volume.restrict Q, x ∈ Q :=
    ae_restrict_mem (cube_measurable _ (by positivity))
  have hs (x : Vec d) (hx : x ∈ Q) (t : ℝ) :
      HasSum (fun i => layer M (m i) x * t) t := by
    have hh := (face_series M x hx).mul_right t
    rw [one_mul] at hh
    exact hh
  apply hasSum_integral_of_dominated_convergence
    (F := fun i x => layer M (m i) x * w x) (fun i x => layer M (m i) x * ‖w x‖)
  · intro i
    exact (layer_smooth M _).continuous.aestronglyMeasurable.mul hw.aestronglyMeasurable
  · intro i
    filter_upwards with x
    rw [norm_mul, Real.norm_eq_abs (layer _ _ _),
      abs_of_nonneg (show 0 ≤ layer M (m i) x from (face_diff_bounds M _ x).1)]
  · exact hQ.mono fun x hx => (hs x hx _).summable
  · exact (Integrable.norm hw).congr (hQ.mono fun x hx => (hs x hx _).tsum_eq.symm)
  · exact hQ.mono fun x hx => hs x hx _

end SpontaneousStochasticity.UniformRates.Whitney
