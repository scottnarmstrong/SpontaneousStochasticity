module

public import SpontaneousStochasticity.Holderlocal.TileGrid
public import SpontaneousStochasticity.Holderlocal.TileEstimate
import SpontaneousStochasticity.ZeroTraceNegativeNorm.CubeTransport
import Homogenization.Geometry.TriadicPartition

/-! # Agreement of the local representatives on the closed tiles -/

public section

namespace SpontaneousStochasticity.Holderlocal

open Homogenization MeasureTheory Set

variable {d : ℕ}

abbrev holderGridOpen (m : ℤ) (z : Vec d) (i : Fin d → Fin 9) :=
  openCube (holderTileCenter z (holderGridTile m i)) ((3 : ℝ) ^ (m - 1))

private theorem holderGrid_adjacent_eq {m : ℤ} {z : Vec d} {i j : Fin d → Fin 9}
    (k : Fin d) (hkj : (i k : ℕ) + 1 = (j k : ℕ)) (hrest : ∀ l, l ≠ k → i l = j l)
    (u : H1Function (openCube z ((3 : ℝ) ^ (m + 2)))) {v w : Vec d → ℝ}
    (hv : ContinuousOn v (closure (holderGridOpen m z i)))
    (hw : ContinuousOn w (closure (holderGridOpen m z j)))
    (hev : v =ᵐ[volume.restrict (holderGridOpen m z i)] u.toFun)
    (hew : w =ᵐ[volume.restrict (holderGridOpen m z j)] u.toFun) :
    EqOn v w (closure (holderGridOpen m z i) ∩ closure (holderGridOpen m z j)) := by
  apply holderlocal_tile_trace (holderGridTile m i) (holderGridTile m j) k _ _ u hv hw hev hew
  · rw [holderGridTile_center, holderGridTile_center]
    have hn : (j k : ℝ) = (i k : ℝ) + 1 := by exact_mod_cast hkj.symm
    rw [hn]
    ring
  · intro l hl
    rw [holderGridTile_center, holderGridTile_center, hrest l hl]

private theorem gridTile_values_eq {m : ℤ} {z : Vec d}
    (u : H1Function (openCube z ((3 : ℝ) ^ (m + 2)))) (v : (Fin d → Fin 9) → Vec d → ℝ)
    (hc : ∀ i, ContinuousOn (v i) (closure (holderGridOpen m z i)))
    (he : ∀ i, v i =ᵐ[volume.restrict (holderGridOpen m z i)] u.toFun)
    (x : Vec d) (i j : Fin d → Fin 9)
    (hi : x ∈ closure (holderGridOpen m z i)) (hj : x ∈ closure (holderGridOpen m z j)) :
    v i x = v j x := by
  classical
  let r : ℝ := (3 : ℝ) ^ (m - 1)
  have hr : 0 < r := by dsimp [r]; positivity
  have H (a b : Fin d → Fin 9)
      (ha : x ∈ closure (holderGridOpen m z a)) (hb : x ∈ closure (holderGridOpen m z b))
      (k : Fin d) (hrest : ∀ l, l ≠ k → a l = b l) :
      v a x = v b x := by
    have ha' := (mem_closure_holderGridTile_iff m z a x).mp ha k
    have hb' := (mem_closure_holderGridTile_iff m z b x).mp hb k
    have hab : (b k : ℝ) ≤ (a k : ℝ) + 1 := by
      have hh := hb'.1.trans ha'.2
      have h := (mul_le_mul_iff_of_pos_right hr).mp (by dsimp only [r]; linarith only [hh] :
        ((b k : ℝ) - 9 / 2) * r ≤ ((a k : ℝ) - 7 / 2) * r)
      linarith only [h]
    have hba : (a k : ℝ) ≤ (b k : ℝ) + 1 := by
      have hh := ha'.1.trans hb'.2
      have h := (mul_le_mul_iff_of_pos_right hr).mp (by dsimp only [r]; linarith only [hh] :
        ((a k : ℝ) - 9 / 2) * r ≤ ((b k : ℝ) - 7 / 2) * r)
      linarith only [h]
    have hab' : (b k : ℕ) ≤ (a k : ℕ) + 1 := by exact_mod_cast hab
    have hba' : (a k : ℕ) ≤ (b k : ℕ) + 1 := by exact_mod_cast hba
    by_cases h : a k = b k
    · have heq : a = b := by
        funext l
        by_cases hl : l = k
        · subst l; exact h
        · exact hrest l hl
      rw [heq]
    · have hne : (a k : ℕ) ≠ (b k : ℕ) := fun hn => h (Fin.ext hn)
      have hd : (a k : ℕ) + 1 = (b k : ℕ) ∨ (b k : ℕ) + 1 = (a k : ℕ) := by omega
      rcases hd with hd | hd
      · exact holderGrid_adjacent_eq k hd hrest u (hc a) (hc b) (he a) (he b) ⟨ha, hb⟩
      · exact (holderGrid_adjacent_eq k hd (fun l hl => (hrest l hl).symm)
          u (hc b) (hc a) (he b) (he a) ⟨hb, ha⟩).symm
  let p (S : Finset (Fin d)) (k : Fin d) := if k ∈ S then j k else i k
  have hpx (S : Finset (Fin d)) : x ∈ closure (holderGridOpen m z (p S)) := by
    apply (mem_closure_holderGridTile_iff m z (p S) x).2
    intro k
    by_cases hk : k ∈ S
    · simpa only [p, ite_eq_left hk] using (mem_closure_holderGridTile_iff m z j x).mp hj k
    · simpa only [p, ite_eq_right hk] using (mem_closure_holderGridTile_iff m z i x).mp hi k
  have hS (S : Finset (Fin d)) : v i x = v (p S) x := by
    induction S using Finset.induction_on with
    | empty => rfl
    | insert k S _ hind =>
      refine hind.trans (H _ _ (hpx S) (hpx (insert k S)) k fun l hl => ?_)
      simp only [p, Finset.mem_insert, hl, false_or]
  simpa only [p, Finset.mem_univ, ite_true] using hS Finset.univ

/-- The representatives agree on every common boundary point, including
points shared by more than two tiles. -/
theorem holderlocal_trace_patch {m : ℤ} {z : Vec d}
    (u : H1Function (openCube z ((3 : ℝ) ^ (m + 2)))) (v : (Fin d → Fin 9) → Vec d → ℝ)
    (hc : ∀ i, ContinuousOn (v i) (closure (holderGridOpen m z i)))
    (he : ∀ i, v i =ᵐ[volume.restrict (holderGridOpen m z i)] u.toFun) :
    ∀ x ∈ openCube z ((3 : ℝ) ^ (m + 1)), ∃! y : ℝ,
      ∀ i, x ∈ closure (holderGridOpen m z i) → y = v i x := by
  intro x hx
  obtain ⟨i, hi⟩ := exists_mem_closure_holderGridTile m z hx
  exact ⟨v i x, fun j hj => gridTile_values_eq u v hc he x i j hi hj, fun _ hy => hy i hi⟩

end SpontaneousStochasticity.Holderlocal
