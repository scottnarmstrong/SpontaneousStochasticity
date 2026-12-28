module

public import SpontaneousStochasticity.Statements.Defs.OpenCube
public import Mathlib.Topology.Algebra.Ring.Real
public import Mathlib.Topology.Constructions.SumProd
import SpontaneousStochasticity.LocalBlock.BoundaryGeometry
import Mathlib.Algebra.Order.Round
import SpontaneousStochasticity.Classical.CubeGeometry

/-! A common mesh for all remaining times. -/

public section

namespace SpontaneousStochasticity.Sharp.Dyadic

open Homogenization Set

noncomputable section

variable {d : ℕ} {B γ : ℝ}

theorem cube_mono (z : Vec d) {u v : ℝ} (h : u ≤ v) :
    openCube z u ⊆ openCube z v := by
  intro x hx
  exact mem_pi.mpr fun i hi => Ioo_subset_Ioo (by linarith : z i - v/2 ≤ z i - u/2)
    (by linarith : z i + u/2 ≤ z i + v/2) (mem_pi.mp hx i hi)

theorem cube_open (z : Vec d) {u : ℝ} (hu : 0 < u) : IsOpen (openCube z u) := by
  rw [Classical.openCube_eq_supBall z hu]
  exact Metric.isOpen_ball

theorem cube_center (z : Vec d) {u : ℝ} (hu : 0 < u) : z ∈ openCube z u := by
  rw [Classical.openCube_eq_supBall z hu]
  exact Metric.mem_ball_self (half_pos hu)

/-- A single finite mesh covers the large cube even at the shortest time.
The origin is retained for the full-time exit estimate. -/
theorem mesh (d : ℕ) (hg : 0 < γ) (hg' : γ ≤ 1) (hb : 0 < B) :
    ∃ Z : Finset (Vec d), 0 ∈ Z ∧ (Z.card : ℝ) ≤ (50 * γ⁻¹) ^ d ∧
      ∀ x ∈ openCube (0 : Vec d) (3 * B), ∃ z ∈ Z, x ∈ openCube z (B * γ / 6) := by
  classical
  let a := B * γ / 12
  have ha : 0 < a := by unfold a; positivity
  let N := ⌈20 * γ⁻¹⌉₊
  let f (k : Fin d → ℤ) : Vec d := fun i => a * (k i : ℝ)
  let G := LocalBlock.localBlock_parentGrid d N
  refine ⟨G.image f, Finset.mem_image.mpr ⟨0, ?_, ?_⟩, ?_, ?_⟩
  · exact Finset.mem_Icc.mpr ⟨fun _ => neg_nonpos.mpr (Int.natCast_nonneg N),
      fun _ => Int.natCast_nonneg N⟩
  · ext i
    simp [f]
  · have hn : (N : ℝ) < 20 * γ⁻¹ + 1 := Nat.ceil_lt_add_one (by positivity)
    have hi : 1 ≤ γ⁻¹ := one_le_inv₀ hg |>.mpr hg'
    have hc : ((G.image f).card : ℝ) ≤ (G.card : ℝ) := by exact_mod_cast Finset.card_image_le
    unfold G at hc
    rw [LocalBlock.localBlock_card_parentGrid] at hc
    push_cast at hc
    exact hc.trans (pow_le_pow_left₀ (by positivity) (by linarith) d)
  intro x hx
  let k := fun i => round (x i / a)
  have he (i : Fin d) : |x i - f k i| ≤ a * (1/2) := by
    have heq : x i - f k i = a * (x i / a - (k i : ℝ)) := by
      rw [mul_sub, mul_div_cancel₀ _ ha.ne']
    rw [heq, abs_mul, abs_of_pos ha]
    exact mul_le_mul_of_nonneg_left (abs_sub_round _) ha.le
  refine ⟨f k, Finset.mem_image.mpr ⟨k, ?_, rfl⟩, ?_⟩
  · have hn : 20 * γ⁻¹ ≤ (N : ℝ) := Nat.le_ceil _
    have hl : 20 * B / 12 ≤ a * N := by
      convert mul_le_mul_of_nonneg_left hn ha.le using 1
      unfold a
      field_simp
    have hu : a ≤ B / 12 := by unfold a; gcongr; exact mul_le_of_le_one_right hb.le hg'
    have hk (i : Fin d) : -(N : ℤ) ≤ k i ∧ k i ≤ (N : ℤ) := by
      have hh := mem_pi.mp hx i (mem_univ i)
      change 0 - 3 * B / 2 < x i ∧ x i < 0 + 3 * B / 2 at hh
      have hz := abs_le.mp (he i)
      change -(a * (1 / 2)) ≤ x i - a * (k i : ℝ) ∧ x i - a * (k i : ℝ) ≤ _ at hz
      have h₁ : a * (-(N : ℝ)) ≤ a * (k i : ℝ) := by linarith
      have h₂ : a * (k i : ℝ) ≤ a * N := by linarith
      exact ⟨by exact_mod_cast le_of_mul_le_mul_left h₁ ha,
        by exact_mod_cast le_of_mul_le_mul_left h₂ ha⟩
    exact Finset.mem_Icc.mpr ⟨fun i => (hk i).1, fun i => (hk i).2⟩
  · apply mem_pi.mpr
    intro i _
    have hh := abs_le.mp (he i)
    change f k i - B * γ / 6 / 2 < x i ∧ x i < f k i + B * γ / 6 / 2
    unfold a at hh ha
    constructor <;> linarith only [hh.1, hh.2, ha]

end

end SpontaneousStochasticity.Sharp.Dyadic
