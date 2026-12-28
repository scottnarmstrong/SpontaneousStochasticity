module

public import Algsuperdiff.Section5.Percolation.Lattice
import Mathlib.Data.List.Chain

/-!
# Four-step endpoint extensions of lattice paths

Join close endpoints by moving all coordinates toward their target at once.
Correcting the two endpoints of a trace introduces at most eight sites.
-/

public section

namespace SpontaneousStochasticity.Goodexit

open Algsuperdiff.Section5.Percolation

variable {d : ℕ}

private def latticeStep (a b : Site d) (k : ℕ) : Site d :=
  fun i => a i + max (-(k : ℤ)) (min (k : ℤ) (b i - a i))

private theorem latticeStep_zero (a b : Site d) : latticeStep a b 0 = a := by
  funext i
  simp only [latticeStep, Nat.cast_zero, neg_zero]
  omega

private theorem latticeStep_end {a b : Site d} {k : ℕ} (h : siteDist a b ≤ k) :
    latticeStep a b k = b := by
  funext i
  have hi := (natAbs_sub_le_siteDist a b i).trans h
  simp only [latticeStep]
  omega

private theorem latticeStep_near (a b : Site d) (k : ℕ) :
    siteDist (latticeStep a b k) (latticeStep a b (k + 1)) ≤ 1 := by
  apply Finset.sup_le
  intro i _
  simp only [latticeStep, Nat.cast_add, Nat.cast_one]
  omega

private theorem lattice_head_step {a b : Site d} {xs : List (Site d)}
    (hab : siteDist a b ≤ 1) (hx : IsWeakPath (b :: xs)) :
    IsWeakPath (a :: b :: xs) := by
  apply List.IsChain.cons hx
  intro z hz
  have he : b = z := Option.mem_some_iff.mp hz
  exact he ▸ hab

/-- Adding endpoint corrections of at most four lattice steps on each side
of a weak path produces a crossing path. Its vertex set is the union of
the original trace and a set of at most eight added sites. -/
theorem exit_lattice_extend_four {k : ℕ} {Γ : List (Site d)} {a x y b : Site d}
    (hΓ : IsWeakPath Γ) (hx : Γ.head? = some x) (hy : Γ.getLast? = some y)
    (ha : siteDist a x ≤ 4) (hb : siteDist y b ≤ 4)
    (hain : inCube k a) (hbout : ¬inCube (k + 1) b) :
    ∃ Δ : List (Site d), IsPathFrom k Δ ∧
      ∃ E : Finset (Site d), E.card ≤ 8 ∧ Δ.toFinset = Γ.toFinset ∪ E := by
  classical
  let A := [latticeStep a x 0, latticeStep a x 1, latticeStep a x 2, latticeStep a x 3]
  let B := [latticeStep y b 1, latticeStep y b 2, latticeStep y b 3, latticeStep y b 4]
  have hA : IsWeakPath A :=
    lattice_head_step (latticeStep_near a x 0)
      (lattice_head_step (latticeStep_near a x 1)
        (lattice_head_step (latticeStep_near a x 2) (List.isChain_singleton _)))
  have hB : IsWeakPath B :=
    lattice_head_step (latticeStep_near y b 1)
      (lattice_head_step (latticeStep_near y b 2)
        (lattice_head_step (latticeStep_near y b 3) (List.isChain_singleton _)))
  have hAB : IsWeakPath ((A ++ Γ) ++ B) := by
    apply List.IsChain.append (List.IsChain.append hA hΓ ?_) hB
    · intro u hu v hv
      have hΓne : Γ ≠ [] := by rintro rfl; simp at hy
      rw [List.getLast?_append_of_ne_nil _ hΓne, hy] at hu
      have hu' : y = u := Option.mem_some_iff.mp hu
      have hv' : latticeStep y b 1 = v := Option.mem_some_iff.mp hv
      rw [← hu', ← hv']
      simpa only [latticeStep_zero] using latticeStep_near y b 0
    · intro u hu v hv
      have hu' : latticeStep a x 3 = u := Option.mem_some_iff.mp hu
      rw [hx] at hv
      have hv' : x = v := Option.mem_some_iff.mp hv
      rw [← hu', ← hv']
      simpa only [latticeStep_end ha] using latticeStep_near a x 3
  have hhead : ((A ++ Γ) ++ B).head? = some a := by
    simp only [A, List.cons_append, List.head?_cons, latticeStep_zero]
  have hlast : ((A ++ Γ) ++ B).getLast? = some b := by
    rw [List.getLast?_append_of_ne_nil _ (by simp [B])]
    change some (latticeStep y b 4) = some b
    rw [latticeStep_end hb]
  obtain ⟨Δ, hΔ, hvertices⟩ := exists_isPathFrom_of_isWeakPath hAB hhead hlast hain hbout
  refine ⟨Δ, hΔ, A.toFinset ∪ B.toFinset, ?_, ?_⟩
  · have hAc := List.toFinset_card_le A
    have hBc := List.toFinset_card_le B
    exact (Finset.card_union_le _ _).trans (show A.toFinset.card + B.toFinset.card ≤ 8 from
      (add_le_add hAc hBc).trans_eq rfl)
  · rw [hvertices, List.toFinset_append, List.toFinset_append, Finset.union_comm A.toFinset,
      Finset.union_assoc]

private theorem odd_scale_radius (k : ℕ) : 2 * (3 ^ k / 2) + 1 = 3 ^ k :=
  Nat.two_mul_div_two_add_one_of_odd ((show Odd (3 : ℕ) from ⟨1, rfl⟩).pow)

/-- Move the inner endpoint into the open inner cube by at most four diagonal
lattice steps. -/
theorem exit_lattice_inner_endpoint (k : ℕ) (x : Site d)
    (hx : ∀ i, 2 * (x i).natAbs ≤ 3 ^ k + 7) :
    ∃ a : Site d, inCube k a ∧ siteDist a x ≤ 4 := by
  let r : ℤ := ((3 ^ k / 2 : ℕ) : ℤ)
  let a (i : Fin d) : ℤ := max (-r) (min r (x i))
  have hr : 2 * (3 ^ k / 2) + 1 = 3 ^ k := odd_scale_radius k
  refine ⟨a, fun i => ?_, Finset.sup_le fun i _ => ?_⟩
  · have hi := hx i
    dsimp only [a, r]
    omega
  · have hi := hx i
    dsimp only [a, r]
    omega

/-- Move a maximal coordinate of the outer endpoint out of the open outer
cube by at most four lattice steps. -/
theorem exit_lattice_outer_endpoint (k : ℕ) (y : Site d)
    (hy : ∃ i, 3 ^ (k + 1) ≤ 2 * (y i).natAbs + 7) :
    ∃ b : Site d, ¬inCube (k + 1) b ∧ siteDist y b ≤ 4 := by
  classical
  by_cases hout : ¬inCube (k + 1) y
  · exact ⟨y, hout, siteDist_self y ▸ Nat.zero_le _⟩
  have hin : inCube (k + 1) y := not_not.mp hout
  obtain ⟨i, hi⟩ := hy
  let r : ℤ := ((3 ^ (k + 1) / 2 : ℕ) : ℤ) + 1
  let b := Function.update y i (if 0 ≤ y i then r else -r)
  have hr := odd_scale_radius (k + 1)
  have hiyi := hin i
  refine ⟨b, fun h => ?_, Finset.sup_le fun j _ => ?_⟩
  · have h' := h i
    dsimp only [b, r] at h'
    rw [Function.update_self] at h'
    split at h' <;> omega
  · by_cases hji : j = i
    · subst j
      dsimp only [b, r]
      rw [Function.update_self]
      split <;> omega
    · simp only [b, Function.update_of_ne hji, sub_self, Int.natAbs_zero, Nat.zero_le]

end SpontaneousStochasticity.Goodexit
