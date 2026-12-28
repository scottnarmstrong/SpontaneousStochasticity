module

public import Homogenization.Ambient.Euclidean
public import SpontaneousStochasticity.Statements.Defs.OpenCube
public import Mathlib.Algebra.Order.Floor.Semiring
import SpontaneousStochasticity.Classical.CubeGeometry
import Mathlib.Algebra.Order.Floor.Ring

/-! # The chain of unit cubes and its covers by larger cubes -/

public section

namespace SpontaneousStochasticity.Chain

open Homogenization

/-- The center of unit cube (U_j). -/
@[expose] noncomputable def chainCenter {d : ℕ} (e : Vec d) (j : ℕ) : Vec d :=
  ((j : ℝ) / 8) • e

/-- The center of cover cube (V_{ℓ,i}) when the side length is (r = 3^ℓ). -/
@[expose] noncomputable def chainCoverCenter {d : ℕ} (e : Vec d) (r : ℝ) (i : ℕ) : Vec d :=
  ((i : ℝ) * r / 2) • e

private theorem chain_round {s : ℝ} (hs : 0 ≤ s) :
    ∃ i : ℕ, i ≤ ⌈s⌉₊ ∧ |s - i| ≤ 1 / 2 := by
  let i := ⌊s + 1 / 2⌋₊
  have ha : 0 ≤ s + 1 / 2 := by positivity
  have hl := Nat.floor_le ha
  have hu := Nat.lt_floor_add_one (s + 1 / 2)
  have hc : s ≤ (⌈s⌉₊ : ℝ) := Nat.le_ceil s
  refine ⟨i, ?_, abs_le.mpr ⟨?_, ?_⟩⟩
  · have h : (i : ℝ) < (⌈s⌉₊ : ℝ) + 1 := by
      change (⌊s + 1 / 2⌋₊ : ℝ) < _
      linarith only [hl, hc]
    exact Nat.lt_succ_iff.mp (by exact_mod_cast h)
  · change -(1 / 2 : ℝ) ≤ s - (⌊s + 1 / 2⌋₊ : ℝ)
    linarith only [hl]
  · change s - (⌊s + 1 / 2⌋₊ : ℝ) ≤ 1 / 2
    linarith only [hu]

private theorem chainCover_subset_of_close {d : ℕ} {y z : Vec d} {r : ℝ}
    (hr : 3 ≤ r) (hyz : ‖y - z‖ ≤ r / 4) :
    openCube y 1 ⊆ openCube z r := by
  rw [SpontaneousStochasticity.Classical.openCube_eq_supBall y zero_lt_one,
    SpontaneousStochasticity.Classical.openCube_eq_supBall z (by linarith only [hr])]
  intro x hx
  rw [Metric.mem_ball, dist_eq_norm] at hx ⊢
  calc
    ‖x - z‖ = ‖(x - y) + (y - z)‖ := by rw [sub_add_sub_cancel]
    _ ≤ ‖x - y‖ + ‖y - z‖ := norm_add_le _ _
    _ < 1 / 2 + r / 4 := add_lt_add_of_lt_of_le hx hyz
    _ ≤ r / 2 := by linarith only [hr]

/-- At each positive shell level, every unit cube lies inside one of the
listed cover cubes, and the number of cover cubes is at most (4N).
The empty unit chain has no cover condition. -/
theorem chainCover (d : ℕ) (e : Vec d) (he : euclideanNorm e = 1)
    (N l : ℕ) (hN : 0 < N) (hl : 1 ≤ l) :
    let r : ℝ := (3 : ℝ) ^ l
    let m : ℕ := ⌈(N : ℝ) / (4 * r)⌉₊
    m + 1 ≤ 4 * N ∧
      ∀ j < N, ∃ i ≤ m, openCube (chainCenter e j) 1 ⊆
        openCube (chainCoverCenter e r i) r := by
  intro r m
  have hr : 3 ≤ r := by
    change (3 : ℝ) ≤ 3 ^ l
    simpa only [pow_one] using (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 3) hl)
  have hrp : 0 < r := by linarith only [hr]
  have hN' : (0 : ℝ) ≤ N := Nat.cast_nonneg _
  have hmass : (N : ℝ) / (4 * r) ≤ N := by
    apply div_le_self hN'
    linarith only [hr]
  have hm : m ≤ N := Nat.ceil_le.mpr hmass
  refine ⟨by omega, ?_⟩
  intro j hj
  let s : ℝ := (j : ℝ) / (4 * r)
  have hs : 0 ≤ s := by dsimp only [s]; positivity
  obtain ⟨i, hi, hdist⟩ := chain_round hs
  have hsj : s ≤ (N : ℝ) / (4 * r) :=
    div_le_div_of_nonneg_right (by exact_mod_cast hj.le) (by positivity)
  refine ⟨i, hi.trans (Nat.ceil_mono hsj), chainCover_subset_of_close hr ?_⟩
  have hcoef : (j : ℝ) / 8 - (i : ℝ) * r / 2 = (s - i) * (r / 2) := by
    dsimp only [s]
    field_simp
    ring
  have hnorm : ‖e‖ ≤ 1 :=
    (HilbertVec.norm_le_norm_ofVec e).trans_eq ((euclideanNorm_eq_norm_ofVec e).symm.trans he)
  rw [chainCenter, chainCoverCenter, ← sub_smul, hcoef, norm_smul, Real.norm_eq_abs,
    abs_mul, abs_of_nonneg (by positivity : 0 ≤ r / 2)]
  calc
    |s - (i : ℝ)| * (r / 2) * ‖e‖ ≤ |s - (i : ℝ)| * (r / 2) * 1 :=
      mul_le_mul_of_nonneg_left hnorm (by positivity)
    _ ≤ r / 4 := by
      rw [mul_one]
      linarith only [mul_le_mul_of_nonneg_right hdist (by positivity : 0 ≤ r / 2)]

end SpontaneousStochasticity.Chain
