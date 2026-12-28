module

public import SpontaneousStochasticity.Chain.Cover
public import Algsuperdiff.Section5.Support.SiteFamilyFive
import Algsuperdiff.Section5.Support.VecGauge
import SpontaneousStochasticity.Viscous.Data.Freezing
import Mathlib.Order.Interval.Finset.Nat

/-! # Separation and neighbor counts along a line of cubes -/

public section

namespace SpontaneousStochasticity.Chain

open Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Section5.Support

/-- Two closed cubes of common side length (3^l) have the required range
separation when their centers are at least twice the range apart. -/
theorem chainCube_separated {d : ℕ} (e : Vec d) (he : euclideanNorm e = 1)
    (l : ℤ) {r : ℝ} (hr : r = (3 : ℝ) ^ l) {u v : ℝ}
    (huv : 2 * Real.sqrt d * r ≤ |u - v|) :
    ∀ ⦃x y : Vec d⦄, x ∈ closedCubeAt (u • e) l → y ∈ closedCubeAt (v • e) l →
      Real.sqrt d * r ≤ vecNorm (x - y) := by
  intro x y hx hy
  rw [closedCubeAt_eq_closedBall, Metric.mem_closedBall, dist_eq_norm, ← hr] at hx hy
  have hx' := (vecNorm_le_sqrt_dim_mul_norm (x - u • e)).trans
    (mul_le_mul_of_nonneg_left hx (Real.sqrt_nonneg _))
  have hy' := (vecNorm_le_sqrt_dim_mul_norm (y - v • e)).trans
    (mul_le_mul_of_nonneg_left hy (Real.sqrt_nonneg _))
  have hnorm : vecNorm (u • e - v • e) = |u - v| := by
    rw [← sub_smul, vecNorm_smul, Viscous.viscous_vecNorm_eq_euclideanNorm e, he, mul_one]
  have htriangle (a b : Vec d) : vecNorm (a + b) ≤ vecNorm a + vecNorm b := by
    change ‖WithLp.toLp 2 (a + b)‖ ≤ ‖WithLp.toLp 2 a‖ + ‖WithLp.toLp 2 b‖
    exact norm_add_le (WithLp.toLp 2 a) (WithLp.toLp 2 b)
  have heq : u • e - v • e = -(x - u • e) + ((x - y) + (y - v • e)) := by abel
  have hn : vecNorm (-(x - u • e)) = vecNorm (x - u • e) := by
    simp only [Viscous.viscous_vecNorm_eq_euclideanNorm, euclideanNorm_neg]
  have ht := (htriangle (-(x - u • e)) ((x - y) + (y - v • e))).trans
    (add_le_add_right (htriangle (x - y) (y - v • e)) _)
  rw [← heq, hnorm, hn] at ht
  linarith only [huv, ht, hx', hy']

/-- The nonzero integer offsets of magnitude less than a real radius. -/
@[expose] noncomputable def chainNeighbors (R : ℝ) (j : ℕ) : Finset ℕ :=
  (Finset.Icc (j - (⌈R⌉₊ - 1)) (j + (⌈R⌉₊ - 1))).erase j

theorem mem_chainNeighbors_of_lt {R : ℝ} {i j : ℕ} (hij : i ≠ j)
    (h : |(i : ℝ) - j| < R) : i ∈ chainNeighbors R j := by
  unfold chainNeighbors
  have hlt : |(i : ℝ) - j| < (⌈R⌉₊ : ℝ) := h.trans_le (Nat.le_ceil R)
  have hl' : (j : ℝ) < i + (⌈R⌉₊ : ℝ) := by
    linarith only [neg_lt_of_abs_lt hlt]
  have hr' : (i : ℝ) < j + (⌈R⌉₊ : ℝ) := by
    linarith only [lt_of_abs_lt hlt]
  have hl : j < i + ⌈R⌉₊ := by exact_mod_cast hl'
  have hr : i < j + ⌈R⌉₊ := by exact_mod_cast hr'
  have hpos : 0 < ⌈R⌉₊ := by exact_mod_cast (abs_nonneg _).trans_lt hlt
  exact Finset.mem_erase.mpr ⟨hij, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩

theorem chainNeighbors_card_le {R : ℝ} (hR : 0 < R) (j : ℕ) :
    (chainNeighbors R j).card ≤ ⌊2 * R⌋₊ := by
  let k := ⌈R⌉₊ - 1
  have hk : (k : ℝ) ≤ R := by
    have hlt := Nat.ceil_lt_add_one hR.le
    have hpos : 0 < ⌈R⌉₊ := by exact_mod_cast hR.trans_le (Nat.le_ceil R)
    dsimp only [k]
    rw [Nat.cast_sub hpos, Nat.cast_one]
    linarith only [hlt]
  have hcard : (chainNeighbors R j).card ≤ 2 * k := by
    change ((Finset.Icc (j - k) (j + k)).erase j).card ≤ _
    rw [Finset.card_erase_of_mem (Finset.mem_Icc.mpr ⟨by omega, by omega⟩), Nat.card_Icc]
    omega
  exact hcard.trans ((Nat.le_floor_iff (by positivity)).mpr (by
    push_cast
    linarith only [hk]))

end SpontaneousStochasticity.Chain
