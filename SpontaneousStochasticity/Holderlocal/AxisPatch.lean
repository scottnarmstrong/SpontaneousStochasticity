module

public import SpontaneousStochasticity.Holderlocal.TileGrid
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Homogenization.Ambient.Euclidean

/-! # Patching Hölder estimates along coordinate segments -/

public section

namespace SpontaneousStochasticity.Holderlocal

open Homogenization Set
open scoped BigOperators

private theorem grid_sum_pow_le {α : ℝ} (hα : 3 / 4 ≤ α) (hα₁ : α ≤ 1)
    (a : ℕ → ℝ) (ha : ∀ i ∈ Finset.range 9, 0 ≤ a i) :
    (∑ i ∈ Finset.range 9, a i ^ α) ≤ 2 * (∑ i ∈ Finset.range 9, a i) ^ α := by
  let S := ∑ i ∈ Finset.range 9, a i
  have hS : 0 ≤ S := Finset.sum_nonneg ha
  have h := (Real.concaveOn_rpow (by linarith : 0 ≤ α) hα₁).le_map_sum
    (t := Finset.range 9) (w := fun _ => (1 / 9 : ℝ)) (p := a)
    (fun _ _ => by norm_num) (by simp) ha
  simp only [smul_eq_mul, ← Finset.mul_sum] at h
  change (1 / 9 : ℝ) * (∑ i ∈ Finset.range 9, a i ^ α) ≤ ((1 / 9 : ℝ) * S) ^ α at h
  rw [Real.mul_rpow (by norm_num) hS] at h
  have hδ : ((1 / 9 : ℝ) ^ α) ≤ (1 / 9 : ℝ) ^ (3 / 4 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) hα
  have htwo : 9 * (1 / 9 : ℝ) ^ (3 / 4 : ℝ) ≤ 2 := by
    have hrew : (9 : ℝ) * (1 / 9 : ℝ) ^ (3 / 4 : ℝ) = (9 : ℝ) ^ (1 / 4 : ℝ) := by
      rw [one_div, ← Real.rpow_neg_one (9 : ℝ), ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 9)]
      conv_lhs => lhs; rw [← Real.rpow_one (9 : ℝ)]
      rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 9)]
      congr 1
      norm_num
    rw [hrew]
    calc
      _ ≤ ((2 : ℝ) ^ (4 : ℝ)) ^ (1 / 4 : ℝ) :=
        Real.rpow_le_rpow (by norm_num) (by norm_num [Real.rpow_ofNat]) (by norm_num)
      _ = _ := by rw [← Real.rpow_mul (by norm_num)]; norm_num
  have h' := mul_le_mul_of_nonneg_left h (by norm_num : (0 : ℝ) ≤ 9)
  rw [← mul_assoc, show (9 : ℝ) * (1 / 9) = 1 by norm_num, one_mul] at h'
  calc
    _ ≤ 9 * ((1 / 9 : ℝ) ^ α * S ^ α) := h'
    _ ≤ _ := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left hδ (by norm_num)).trans htwo)
        (Real.rpow_nonneg hS _)

private theorem holderGrid_axis_distance {d : ℕ} (x : Vec d) (i : Fin d) (a b : ℝ) :
    euclideanDist (Function.update x i a) (Function.update x i b) = |a - b| := by
  rw [euclideanDist, euclideanNorm, vecNormSq]
  have hsum : ∑ j : Fin d, (Function.update x i a - Function.update x i b) j ^ 2 = (a - b) ^ 2 := by
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hj
      simp [Function.update_of_ne hj]
    · simp
  simp only [vecDot, ← sq]
  rw [hsum, Real.sqrt_sq_eq_abs]

/-- Using the same Hölder bound in each grid tile gives the bound with twice
that constant along a coordinate segment in the inner cube. -/
theorem holderlocal_patch_along_axis {d : ℕ} {m : ℤ} {z : Vec d}
    {α K : ℝ} (hα : 3 / 4 ≤ α) (hα₁ : α ≤ 1) (hK : 0 ≤ K) (f : Vec d → ℝ)
    (hlocal : ∀ i : Fin d → Fin 9,
      ∀ p ∈ openCube z ((3 : ℝ) ^ (m + 1)),
      ∀ q ∈ openCube z ((3 : ℝ) ^ (m + 1)),
        p ∈ closure (openCube (holderTileCenter z (holderGridTile m i)) ((3 : ℝ) ^ (m - 1))) →
        q ∈ closure (openCube (holderTileCenter z (holderGridTile m i)) ((3 : ℝ) ^ (m - 1))) →
        |f p - f q| ≤ K * euclideanDist p q ^ α)
    (x : Vec d) (i : Fin d) {a b : ℝ} (hab : a ≤ b)
    (ha : Function.update x i a ∈ openCube z ((3 : ℝ) ^ (m + 1)))
    (hb : Function.update x i b ∈ openCube z ((3 : ℝ) ^ (m + 1))) :
    |f (Function.update x i b) - f (Function.update x i a)| ≤ 2 * K * (b - a) ^ α := by
  classical
  let r : ℝ := (3 : ℝ) ^ (m - 1)
  have hr : 0 < r := by dsimp [r]; positivity
  let e (n : ℕ) := z i + ((n : ℝ) - 9 / 2) * r
  let t (n : ℕ) := min b (max a (e n))
  let p (n : ℕ) := Function.update x i (t n)
  have htmono (n : ℕ) : t n ≤ t (n + 1) := by
    apply min_le_min le_rfl (max_le_max le_rfl ?_)
    dsimp [e]
    push_cast
    linarith only [hr]
  have hbox (n : ℕ) : a ≤ t n ∧ t n ≤ b :=
    ⟨le_min hab (le_max_left _ _), min_le_left _ _⟩
  have hp (n : ℕ) : p n ∈ openCube z ((3 : ℝ) ^ (m + 1)) := by
    intro j hj
    by_cases h : j = i
    · subst j
      have ha' := ha i hj
      have hb' := hb i hj
      simp only [Function.update_self] at ha' hb'
      simpa only [p, Function.update_self, Set.mem_Ioo] using
        And.intro (ha'.1.trans_le (hbox n).1) ((hbox n).2.trans_lt hb'.2)
    · simpa only [p, Function.update_of_ne h] using ha j hj
  have ht0 : t 0 = a := by
    have h := (ha i (Set.mem_univ _)).1
    simp only [Function.update_self, holderGrid_side] at h
    change z i - 9 * r / 2 < a at h
    have he : e 0 ≤ a := by simp [e]; linarith only [h]
    dsimp only [t]
    rw [max_eq_left he, min_eq_right hab]
  have ht9 : t 9 = b := by
    have h := (hb i (Set.mem_univ _)).2
    simp only [Function.update_self, holderGrid_side] at h
    change b < z i + 9 * r / 2 at h
    have he : b ≤ e 9 := by norm_num [e]; linarith only [h]
    dsimp only [t]
    exact min_eq_left (he.trans (le_max_right _ _))
  obtain ⟨j, hj⟩ := exists_mem_closure_holderGridTile m z ha
  have hs (n : ℕ) (hn : n ∈ Finset.range 9) :
      |f (p (n + 1)) - f (p n)| ≤ K * (t (n + 1) - t n) ^ α := by
    by_cases h : t n = t (n + 1)
    · have hp' : p n = p (n + 1) := congrArg (Function.update x i) h
      rw [hp', sub_self, abs_zero]
      exact mul_nonneg hK (Real.rpow_nonneg (sub_nonneg.mpr (htmono n)) _)
    have hlt : t n < t (n + 1) := lt_of_le_of_ne (htmono n) h
    have hlo : e n ≤ t n := by
      by_cases hle : b ≤ max a (e n)
      · have : t n = b := min_eq_left hle
        exact ((hlt.trans_le (hbox (n + 1)).2).not_ge this.ge).elim
      · exact le_max_right a (e n) |>.trans_eq (min_eq_right (not_le.mp hle).le).symm
    have hhi : t (n + 1) ≤ e (n + 1) := by
      by_cases hle : e (n + 1) ≤ a
      · have : t (n + 1) = a := by dsimp only [t]; rw [max_eq_left hle, min_eq_right hab]
        exact ((hlt.trans_le this.le).not_ge (hbox n).1).elim
      · exact (min_le_right b _).trans_eq (max_eq_right (not_le.mp hle).le)
    let k := Function.update j i ⟨n, Finset.mem_range.mp hn⟩
    have hmem {v : ℕ} (hl : e n ≤ t v) (hu : t v ≤ e (n + 1)) :
        p v ∈ closure (openCube (holderTileCenter z (holderGridTile m k)) r) := by
      apply (mem_closure_holderGridTile_iff m z k (p v)).2
      intro c
      by_cases hc : c = i
      · subst c
        simp only [k, p, Function.update_self, Fin.val_mk]
        change e n ≤ t v ∧ t v ≤ z i + ((n : ℝ) - 7 / 2) * r
        exact ⟨hl, hu.trans_eq (by dsimp [e]; push_cast; ring)⟩
      · simpa only [k, p, Function.update_of_ne hc] using
          (mem_closure_holderGridTile_iff m z j (Function.update x i a)).mp hj c
    have hh := hlocal k (p (n + 1)) (hp _) (p n) (hp _)
      (hmem (hlo.trans hlt.le) hhi) (hmem hlo (hlt.le.trans hhi))
    simpa only [p, holderGrid_axis_distance, abs_of_nonneg (sub_nonneg.mpr hlt.le)] using hh
  have hsum : ∑ n ∈ Finset.range 9, (t (n + 1) - t n) = b - a := by
    rw [Finset.sum_range_sub, ht9, ht0]
  have hp0 : p 0 = Function.update x i a := congrArg (Function.update x i) ht0
  have hp9 : p 9 = Function.update x i b := congrArg (Function.update x i) ht9
  rw [← hp0, ← hp9, ← Finset.sum_range_sub (fun n => f (p n)) 9]
  calc
    _ ≤ ∑ n ∈ Finset.range 9, |f (p (n + 1)) - f (p n)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ K * ∑ n ∈ Finset.range 9, (t (n + 1) - t n) ^ α := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum hs
    _ ≤ _ := by
      have hh := grid_sum_pow_le hα hα₁ (fun n => t (n + 1) - t n)
        (fun n _ => sub_nonneg.mpr (htmono n))
      rw [hsum] at hh
      exact (mul_le_mul_of_nonneg_left hh hK).trans_eq (by ring)

end SpontaneousStochasticity.Holderlocal
