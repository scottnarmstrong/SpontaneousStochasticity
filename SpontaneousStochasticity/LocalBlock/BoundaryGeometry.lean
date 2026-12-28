module

public import SpontaneousStochasticity.Statements.Defs.OpenCube
public import Mathlib.Data.Pi.Interval
public import Mathlib.Data.Int.Interval
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The exterior layer in the triadic cell assignment -/

public section

namespace SpontaneousStochasticity.LocalBlock

open Homogenization

/-- The box of parent indices at most `N` steps from the origin in each coordinate. -/
@[expose] def localBlock_parentGrid (d N : ℕ) : Finset (Fin d → ℤ) :=
  Finset.Icc (fun _ => -(N : ℤ)) (fun _ => (N : ℤ))

private theorem localBlock_mem_parentGrid {d N : ℕ} {a : Fin d → ℤ} :
    a ∈ localBlock_parentGrid d N ↔ ∀ i, -(N : ℤ) ≤ a i ∧ a i ≤ (N : ℤ) := by
  simp only [localBlock_parentGrid, Finset.mem_Icc, Pi.le_def, forall_and]

/-- Every parent which receives a child meeting the top cube is at most
one lattice layer outside the interior grid. -/
theorem localBlock_assignedParent_mem_outerGrid {d N : ℕ} {B b : ℝ} (hB : 0 < B)
    (hb : b < B) {a : Fin d → ℤ} {y : Vec d}
    (hy : ∀ i, B * (a i : ℝ) - B / 2 ≤ y i ∧ y i < B * (a i : ℝ) + B / 2)
    (hmeets : (openCube y b ∩ openCube 0 ((2 * (N : ℝ) + 1) * B)).Nonempty) :
    a ∈ localBlock_parentGrid d (N + 1) := by
  obtain ⟨x, hxy, hxQ⟩ := hmeets
  rw [localBlock_mem_parentGrid]
  intro i
  have hc := (Set.mem_pi.1 hxy) i (Set.mem_univ i)
  have ht := (Set.mem_pi.1 hxQ) i (Set.mem_univ i)
  change y i - b / 2 < x i ∧ x i < y i + b / 2 at hc
  change 0 - (2 * (N : ℝ) + 1) * B / 2 < x i ∧
    x i < 0 + (2 * (N : ℝ) + 1) * B / 2 at ht
  have hside : (2 * (N : ℝ) + 1) * B / 2 = (N : ℝ) * B + B / 2 := by ring
  rw [hside] at ht
  have hlo : -((N : ℝ) + 2) * B < (a i : ℝ) * B := by
    calc
      _ = -((N : ℝ) * B) - 2 * B := by ring
      _ < B * (a i : ℝ) := by linarith only [hc.2, ht.1, (hy i).2, hb, hB]
      _ = _ := mul_comm _ _
  have hhi : (a i : ℝ) * B < ((N : ℝ) + 2) * B := by
    calc
      _ = B * (a i : ℝ) := mul_comm _ _
      _ < (N : ℝ) * B + 2 * B := by linarith only [hc.1, ht.2, (hy i).1, hb, hB]
      _ = _ := by ring
  have hl : -((N : ℤ) + 2) < a i := by
    exact_mod_cast (lt_of_mul_lt_mul_right hlo hB.le)
  have hh : a i < (N : ℤ) + 2 := by
    exact_mod_cast (lt_of_mul_lt_mul_right hhi hB.le)
  omega

/-- Interior parents are exactly the centered grid. The center itself lies
in the parent cube, so necessity only uses that point and integrality. -/
theorem localBlock_parentCube_subset_iff {d N : ℕ} {B : ℝ} (hB : 0 < B)
    (a : Fin d → ℤ) :
    openCube (fun i => B * (a i : ℝ)) B ⊆ openCube 0 ((2 * (N : ℝ) + 1) * B) ↔
      a ∈ localBlock_parentGrid d N := by
  rw [localBlock_mem_parentGrid]
  have hside : (2 * (N : ℝ) + 1) * B / 2 = (N : ℝ) * B + B / 2 := by ring
  constructor
  · intro hs i
    have hc : (fun j => B * (a j : ℝ)) ∈ openCube (fun j => B * (a j : ℝ)) B := by
      exact Set.mem_pi.2 fun j _ => ⟨by linarith, by linarith⟩
    have ht := (Set.mem_pi.1 (hs hc)) i (Set.mem_univ i)
    change 0 - (2 * (N : ℝ) + 1) * B / 2 < B * (a i : ℝ) ∧
      B * (a i : ℝ) < 0 + (2 * (N : ℝ) + 1) * B / 2 at ht
    rw [hside] at ht
    have hlo : B * (-(N : ℝ) - 1) < B * (a i : ℝ) := by
      calc
        _ = -((N : ℝ) * B) - B := by ring
        _ < _ := by linarith only [ht.1, hB]
    have hhi : B * (a i : ℝ) < B * ((N : ℝ) + 1) := by
      calc
        _ < (N : ℝ) * B + B := by linarith only [ht.2, hB]
        _ = _ := by ring
    have hl : -(N : ℤ) - 1 < a i := by
      exact_mod_cast (lt_of_mul_lt_mul_left hlo hB.le)
    have hh : a i < (N : ℤ) + 1 := by
      exact_mod_cast (lt_of_mul_lt_mul_left hhi hB.le)
    omega
  · intro ha x hx
    apply Set.mem_pi.2
    intro i _
    have hc := (Set.mem_pi.1 hx) i (Set.mem_univ i)
    change B * (a i : ℝ) - B / 2 < x i ∧ x i < B * (a i : ℝ) + B / 2 at hc
    change 0 - (2 * (N : ℝ) + 1) * B / 2 < x i ∧
      x i < 0 + (2 * (N : ℝ) + 1) * B / 2
    rw [hside]
    have ha₁ : -(N : ℝ) ≤ (a i : ℝ) := by exact_mod_cast (ha i).1
    have ha₂ : (a i : ℝ) ≤ (N : ℝ) := by exact_mod_cast (ha i).2
    have hl := mul_le_mul_of_nonneg_right ha₁ hB.le
    have hu := mul_le_mul_of_nonneg_right ha₂ hB.le
    rw [neg_mul, mul_comm (a i : ℝ)] at hl
    rw [mul_comm (a i : ℝ)] at hu
    exact ⟨by linarith only [hl, hc.1], by linarith only [hu, hc.2]⟩

/-- The cardinality of the interior parent grid in units of the parent side. -/
theorem localBlock_card_parentGrid (d N : ℕ) :
    (localBlock_parentGrid d N).card = (2 * N + 1) ^ d := by
  rw [localBlock_parentGrid, Pi.card_Icc]
  simp only [Int.card_Icc]
  have h : ((N : ℤ) + 1 - -(N : ℤ)).toNat = 2 * N + 1 := by omega
  simp only [h, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- The exact size of the extra layer bounds the number of exterior groups. -/
theorem localBlock_card_exteriorParents {d N : ℕ} {groups : Finset (Fin d → ℤ)}
    (hgroups : groups ⊆ localBlock_parentGrid d (N + 1)) :
    (groups \ localBlock_parentGrid d N).card ≤ (2 * (N + 1) + 1) ^ d - (2 * N + 1) ^ d := by
  classical
  have hsub : localBlock_parentGrid d N ⊆ localBlock_parentGrid d (N + 1) := by
    intro a ha
    rw [localBlock_mem_parentGrid] at ha ⊢
    intro i
    have hi := ha i
    omega
  calc
    _ ≤ (localBlock_parentGrid d (N + 1) \ localBlock_parentGrid d N).card :=
      Finset.card_le_card fun a ha => Finset.mem_sdiff.2
        ⟨hgroups (Finset.mem_sdiff.1 ha).1, (Finset.mem_sdiff.1 ha).2⟩
    _ = _ := by rw [Finset.card_sdiff_of_subset hsub, localBlock_card_parentGrid,
      localBlock_card_parentGrid]

/-- The extra-layer count divided by the interior count is bounded by a
dimensional constant times the reciprocal of the side ratio. This is a
counting estimate. -/
theorem localBlock_exteriorFraction_le {d N : ℕ} {groups : Finset (Fin d → ℤ)}
    (hgroups : groups ⊆ localBlock_parentGrid d (N + 1)) :
    ((groups \ localBlock_parentGrid d N).card : ℝ) / (localBlock_parentGrid d N).card ≤
      (2 * d * (3 : ℝ) ^ (d - 1)) / (2 * (N : ℝ) + 1) := by
  let K : ℝ := 2 * (N : ℝ) + 1
  have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have hK : 1 ≤ K := by dsimp [K]; linarith only [hN]
  have hKpos : 0 < K := zero_lt_one.trans_le hK
  have hcard : ((localBlock_parentGrid d N).card : ℝ) = K ^ d := by
    rw [localBlock_card_parentGrid]
    push_cast
    rfl
  have hdiff : ((groups \ localBlock_parentGrid d N).card : ℝ) ≤ (K + 2) ^ d - K ^ d := by
    have hs : (2 * N + 1) ^ d ≤ (2 * (N + 1) + 1) ^ d := by gcongr; omega
    have hz := localBlock_card_exteriorParents hgroups
    have hreal : ((groups \ localBlock_parentGrid d N).card : ℝ) ≤
        (((2 * (N + 1) + 1) ^ d - (2 * N + 1) ^ d : ℕ) : ℝ) := by exact_mod_cast hz
    push_cast [Nat.cast_sub hs] at hreal
    convert hreal using 2
    dsimp only [K]
    ring
  cases d with
  | zero =>
    rw [hcard, pow_zero, div_one, Nat.cast_zero, mul_zero, zero_mul, zero_div]
    simpa only [pow_zero, sub_self] using hdiff
  | succ d =>
    have hprod : (K + 2) ^ (d + 1) - K ^ (d + 1) ≤
        2 * (d + 1 : ℕ) * (K + 2) ^ d := by
      have hh := abs_pow_sub_pow_le (K + 2) K (d + 1)
      have he : (K + 2) - K = 2 := by ring
      rw [he, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2),
        abs_of_nonneg (sub_nonneg.mpr (by gcongr; linarith only [hK])),
        abs_of_pos (by linarith only [hK] : 0 < K + 2), abs_of_pos hKpos,
        max_eq_left (by linarith : K ≤ K + 2), Nat.add_sub_cancel] at hh
      exact hh
    have hpow : (K + 2) ^ d ≤ (3 * K) ^ d := by
      exact pow_le_pow_left₀ (by linarith only [hK]) (by linarith only [hK]) d
    rw [hcard]
    change _ / K ^ (d + 1) ≤ (2 * (d + 1 : ℕ) * (3 : ℝ) ^ d) / K
    calc
      _ ≤ (2 * (d + 1 : ℕ) * (3 * K) ^ d) / K ^ (d + 1) :=
        div_le_div_of_nonneg_right
          (hdiff.trans (hprod.trans (mul_le_mul_of_nonneg_left hpow (by positivity))))
          (pow_nonneg hKpos.le _)
      _ = _ := by
        rw [mul_pow, pow_succ]
        field_simp [hKpos.ne']

end SpontaneousStochasticity.LocalBlock
