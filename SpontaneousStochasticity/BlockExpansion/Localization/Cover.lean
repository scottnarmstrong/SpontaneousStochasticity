module

public import SpontaneousStochasticity.BlockExpansion.Interfaces.Groups
import SpontaneousStochasticity.BlockExpansion.Localization.Grid

/-! # Complete groups intersecting the observation cube -/

public section

namespace SpontaneousStochasticity.BlockExpansion.Localization

open Homogenization

variable {d : ℕ} {m h k l : ℤ}

private def Meets (m h : ℤ) (y : Vec d) : Prop :=
  (openCube y ((2/3) * (3 : ℝ) ^ m) ∩ cube (0 : Vec d) (m+h)).Nonempty

private theorem interior {x y : Vec d} (hk : 2 ≤ k) (hl : 2 ≤ l) (hh : k+l+2 ≤ h)
    (hy : y ∈ cube x (m+k)) (hm : Meets m h y) :
    cube x (m+k+l+1) ⊆ cube (0 : Vec d) (m+h+1) := by
  obtain ⟨z, hzy, hz⟩ := hm
  have ha := zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 3) (show m ≤ m+k by omega)
  have hb := zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 3)
    (show m+k+1 ≤ m+h by omega)
  rw [zpow_add_one₀ (by norm_num : (3 : ℝ) ≠ 0)] at hb
  have hc := zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 3)
    (show m+k+l+1 ≤ m+h by omega)
  intro w hw
  apply Set.mem_pi.2
  intro i hi
  have h₁ := Set.mem_pi.1 hw i hi
  have h₂ := Set.mem_pi.1 hy i hi
  have h₃ := Set.mem_pi.1 hzy i hi
  have h₄ := Set.mem_pi.1 hz i hi
  simp only [Set.mem_Ioo, Pi.zero_apply] at h₁ h₂ h₃ h₄ ⊢
  rw [zpow_add_one₀ (by norm_num : (3 : ℝ) ≠ 0)]
  constructor <;> linarith only [ha, hb, hc, h₁, h₂, h₃, h₄, show 0 < (3 : ℝ) ^ m by positivity]

private theorem center_mem (x : Vec d) (j : ℤ) : x ∈ cube x j := by
  apply Set.mem_pi.2
  intro i _
  have hp : 0 < (3 : ℝ) ^ j / 2 := by positivity
  exact ⟨sub_lt_self _ hp, lt_add_of_pos_right _ hp⟩

/-- The enlarged fine window fits even for the extra points in a boundary group. -/
theorem fine_subset {x y : Vec d} (hk : 2 ≤ k) (hl : 2 ≤ l)
    (hy : y ∈ cube x (m+k)) :
    cube y (m+1) ⊆ cube x (m+k+l+1) := by
  have ha := zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 3) (show m+1 ≤ m+k by omega)
  have hb := zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 3)
    (show m+k+1 ≤ m+k+l+1 by omega)
  rw [zpow_add_one₀ (by norm_num : (3 : ℝ) ≠ 0)] at hb
  intro w hw
  apply Set.mem_pi.2
  intro i hi
  have h₁ := Set.mem_pi.1 hw i hi
  have h₂ := Set.mem_pi.1 hy i hi
  simp only [Set.mem_Ioo] at h₁ h₂ ⊢
  constructor <;> linarith only [ha, hb, h₁, h₂, show 0 < (3 : ℝ) ^ (m+k) by positivity]

/-- Proposition 5.3, Step 1. Select all groups meeting through a fine bump
and retain every point of each selected group. -/
theorem cover (d : ℕ) (hk : 2 ≤ k) (hl : 2 ≤ l) (hh : k+l+2 ≤ h) (m : ℤ) :
    ∃ (X S : Finset (Vec d)) (G : Vec d → Finset (Vec d)), GroupCover m h k l X S G := by
  classical
  have hg (x : Vec d) : ∃ G : Finset (Vec d), OnGrid (m+k) x →
      IsGroup m k x G ∧ G.card = 3 ^ (d * (k+1).toNat) := by
    by_cases hx : OnGrid (m+k) x
    · obtain ⟨G, hG, hc⟩ := cell_count (show m-1 ≤ m+k by omega) hx
      rw [show m+k-(m-1) = k+1 by omega] at hc
      exact ⟨G, fun _ => ⟨⟨hx, hG⟩, hc⟩⟩
    exact ⟨∅, fun h => (hx h).elim⟩
  choose G hG using hg
  have h0 : OnGrid (m+h+1) (0 : Vec d) := ⟨0, by ext; simp⟩
  obtain ⟨T, hT, hc⟩ := cell_count (show m+k ≤ m+h+1 by omega) h0
  let P (x : Vec d) := ∃ y, OnGrid (m-1) y ∧ y ∈ cube x (m+k) ∧ Meets m h y
  let X := T.filter P
  have hinter (x : Vec d) (hx : P x) : cube x (m+k+l+1) ⊆ cube 0 (m+h+1) := by
    obtain ⟨y, _, hy, hm⟩ := hx
    exact interior hk hl hh hy hm
  have hX (x : Vec d) : x ∈ X ↔ OnGrid (m+k) x ∧ P x := by
    rw [Finset.mem_filter, hT]
    exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, hinter x h.2 (center_mem _ _)⟩, h.2⟩⟩
  have hcard : X.card ≤ 3 ^ (d * (h-k+1).toNat) := by
    rw [show m+h+1-(m+k) = h-k+1 by omega] at hc
    exact (Finset.card_filter_le _ _).trans_eq hc
  have group (x) (hx : x ∈ X) := hG x ((hX x).mp hx).1
  refine ⟨X, X.biUnion G, G, hX, fun x hx => ⟨(group x hx).1, (group x hx).2,
    hinter x ((hX x).mp hx).2⟩, ?_, fun _ => Finset.mem_biUnion, ?_, hcard, ?_⟩
  · intro x hx z hz hne
    apply Finset.disjoint_left.mpr
    intro y hy hy'
    obtain ⟨hyg, hyx⟩ := ((group x hx).1.2 y).mp hy
    have hyz := (((group z hz).1.2 y).mp hy').2
    exact hne ((unique_cell (show m-1 ≤ m+k by omega) hyg).unique
      ⟨(group x hx).1.1, hyx⟩ ⟨(group z hz).1.1, hyz⟩)
  · intro y hy hm
    obtain ⟨x, ⟨hx, hyx⟩, _⟩ := unique_cell (show m-1 ≤ m+k by omega) hy
    exact Finset.mem_biUnion.mpr ⟨x, (hX x).2 ⟨hx, y, hy, hyx, hm⟩,
      ((hG x hx).1.2 y).2 ⟨hy, hyx⟩⟩
  · calc
      _ ≤ ∑ x ∈ X, (G x).card := Finset.card_biUnion_le
      _ = X.card * 3 ^ (d * (k+1).toNat) := by
        rw [Finset.sum_congr rfl (fun x hx => (group x hx).2), Finset.sum_const, smul_eq_mul]
      _ ≤ 3 ^ (d * (h-k+1).toNat) * 3 ^ (d * (k+1).toNat) := Nat.mul_le_mul_right _ hcard
      _ = _ := by rw [← pow_add, ← Nat.mul_add, show (h-k+1).toNat + (k+1).toNat = (h+2).toNat by omega]

end SpontaneousStochasticity.BlockExpansion.Localization
