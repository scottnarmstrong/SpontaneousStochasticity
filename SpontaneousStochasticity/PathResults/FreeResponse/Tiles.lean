module

public import SpontaneousStochasticity.PathResults.FreeResponse.Mass

/-! # Lipschitz control of odd reflection across the cube faces -/

public section

namespace SpontaneousStochasticity.PathResults.FreeResponse

open Homogenization MarkovProcess MeasureTheory Set Gauss Viscous Sharp
open scoped ENNReal NNReal

noncomputable section

variable {d : ℕ} {γ : ℝ}

variable {l B : ℝ} {f : Wave d}

private def tile (l : ℝ) (x : Vec d) (i : Fin d) : ℤ := ⌊(x i + l/2)/l⌋

private def foldAt (l : ℝ) (k : Fin d → ℤ) (x : Vec d) : Vec d :=
  fun i => (-1:ℝ)^(k i) * (x i - l * k i)

private def sign (k : Fin d → ℤ) : ℂ := ↑(∏ i, (-1:ℝ)^(k i))

private theorem sign_norm (k : Fin d → ℤ) : ‖sign k‖ = 1 := by
  simp [sign]

private theorem odd_eq (hl : 0 < l) (f : Wave d) (x : Vec d) :
    oddExtension 0 l f x = sign (tile l x) * f (foldAt l (tile l x) x) := by
  simp only [oddExtension, sign, tile, Pi.zero_apply, zero_sub, sub_neg_eq_add,
    zero_add, Int.fract]
  congr 2
  funext i
  unfold foldAt tile
  field_simp
  ring

private theorem tile_eq (hl : 0 < l) {x : Vec d} {k : Fin d → ℤ}
    (h : foldAt l k x ∈ openCube 0 l) : tile l x = k := by
  funext i
  have hi := h i (mem_univ i)
  change 0 - l/2 < foldAt l k x i ∧ foldAt l k x i < 0 + l/2 at hi
  have hx : |foldAt l k x i| < l/2 := abs_lt.mpr ⟨by linarith, by linarith⟩
  rw [foldAt, abs_mul, abs_neg_one_zpow, one_mul, abs_lt] at hx
  exact Int.floor_eq_iff.mpr ⟨(le_div_iff₀ hl).mpr (by linarith),
    (div_lt_iff₀ hl).mpr (by linarith)⟩

theorem odd_inside (hl : 0 < l) (f : Wave d) {x : Vec d} (hx : x ∈ openCube 0 l) :
    oddExtension 0 l f x = f x := by
  have h : foldAt l (0 : Fin d → ℤ) x = x := by ext; simp [foldAt]
  rw [odd_eq hl, tile_eq (k := 0) hl (by rwa [h]), h]
  simp [sign]

private theorem fold_dist (l : ℝ) (k : Fin d → ℤ) (x y : Vec d) :
    ‖foldAt l k x - foldAt l k y‖ ≤ ‖x-y‖ := by
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
  intro i
  simp only [Pi.sub_apply, foldAt, ← mul_sub, sub_sub_sub_cancel_right,
    Real.norm_eq_abs, abs_mul, abs_neg_one_zpow, one_mul]
  exact norm_le_pi_norm (x-y) i

private theorem tile_bound (hl : 0 < l) (hB : 0 ≤ B)
    (hf : ∀ x y, ‖f x - f y‖ ≤ B * ‖x-y‖) (hz : ∀ x ∉ openCube 0 l, f x = 0)
    (x y : Vec d) (h : tile l y ≠ tile l x) : ‖oddExtension 0 l f x‖ ≤ B * ‖x-y‖ := by
  have hh := hf (foldAt l (tile l x) x) (foldAt l (tile l x) y)
  rw [hz _ (fun he => h (tile_eq hl he)), sub_zero] at hh
  rw [odd_eq hl, norm_mul, sign_norm, one_mul]
  exact hh.trans (mul_le_mul_of_nonneg_left (fold_dist ..) hB)

/-- A test vanishing outside the cube has an odd extension with at most
twice its Lipschitz constant, even at intersections of several faces. -/
theorem odd_lip (hl : 0 < l) (hB : 0 ≤ B)
    (hf : ∀ x y, ‖f x - f y‖ ≤ B * ‖x-y‖) (hz : ∀ x ∉ openCube 0 l, f x = 0)
    (x y : Vec d) : ‖oddExtension 0 l f x - oddExtension 0 l f y‖ ≤ 2*B * ‖x-y‖ := by
  by_cases h : tile l y = tile l x
  · rw [odd_eq hl, odd_eq hl, h, ← mul_sub, norm_mul, sign_norm, one_mul]
    exact (hf ..).trans (mul_le_mul (by linarith) (fold_dist ..) (norm_nonneg _) (by positivity))
  · have hy := tile_bound hl hB hf hz y x (Ne.symm h)
    rw [norm_sub_rev] at hy
    exact (norm_sub_le ..).trans ((add_le_add (tile_bound hl hB hf hz x y h) hy).trans_eq
      (by ring))

theorem odd_bound (hl : 0 < l) (hf : ∀ x, ‖f x‖ ≤ B) (x : Vec d) :
    ‖oddExtension 0 l f x‖ ≤ B := by
  rw [odd_eq hl, norm_mul, sign_norm, one_mul]
  exact hf _

/-- A displacement of less than one ninth of a side cannot bring a
reflected copy of the central ninth into the cube. -/
theorem odd_outer (hl : 0 < l) (hf : ∀ x ∉ openCube 0 (l/9), ‖f x‖ ≤ B)
    (x : Vec d) (hx : x ∉ openCube 0 (l/9)) (hx' : ‖x‖ < l/2 + l/18) :
    ‖oddExtension 0 l f x‖ ≤ B := by
  rw [odd_eq hl, norm_mul, sign_norm, one_mul]
  apply hf
  intro h
  have hk : tile l x = 0 := by
    funext i
    have hu := (norm_le_pi_norm _ i).trans_lt ((cube_iff (by positivity) _).1 h)
    rw [foldAt, Real.norm_eq_abs, abs_mul, abs_neg_one_zpow, one_mul, abs_lt] at hu
    have hv := abs_lt.mp ((norm_le_pi_norm x i).trans_lt hx')
    have : (-1:ℝ) < (tile l x i : ℝ) ∧ (tile l x i : ℝ) < 1 := by
      constructor <;> apply lt_of_mul_lt_mul_left _ hl.le <;> linarith
    have hi : (-1:ℤ) < tile l x i ∧ tile l x i < 1 := by exact_mod_cast this
    exact show tile l x i = 0 by omega
  rw [hk] at h
  apply hx
  rwa [show foldAt l (0 : Fin d → ℤ) x = x by ext; simp [foldAt]] at h

end

end SpontaneousStochasticity.PathResults.FreeResponse
