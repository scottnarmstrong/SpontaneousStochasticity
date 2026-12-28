module

public import SpontaneousStochasticity.BlockExpansion.Interfaces.Groups
import SpontaneousStochasticity.BlockExpansion.Localization.Grid
import SpontaneousStochasticity.LocalBlock.PartitionIntegral
import SpontaneousStochasticity.Classical.CubeGeometry

/-! # The translated partition on the union of full groups -/

public section

namespace SpontaneousStochasticity.BlockExpansion.Localization

open MeasureTheory Homogenization Interfaces.Dirmean LocalBlock

variable {d : ℕ} {m h k l : ℤ} {X S : Finset (Vec d)} {G : Vec d → Finset (Vec d)}

theorem small_support {B : ℝ} {χ : Vec d → ℝ} (hχ : isDirichletCellBump m B χ)
    (y : Vec d) {x : Vec d} (hx : χ (x - y) ≠ 0) :
    x ∈ openCube y ((2/3) * (3 : ℝ) ^ m) ∧ x ∈ cube y m := by
  have hm := hχ.2.2.1 (subset_tsupport _ hx)
  constructor <;> apply Set.mem_pi.2 <;> intro i hi <;>
    have hmi := Set.mem_pi.1 hm i hi <;>
    simp only [Set.mem_Ioo, Pi.zero_apply, Pi.sub_apply] at hmi ⊢ <;>
    constructor <;> linarith only [hmi, show 0 < (3 : ℝ) ^ m by positivity]

private theorem integral_partition (hc : GroupCover m h k l X S G)
    {B : ℝ} {χ : Vec d → ℝ} (hχ : isDirichletCellBump m B χ)
    (f : Vec d → ℝ) (hf : IntegrableOn f (cube 0 (m+h))) :
    let V := cube (0 : Vec d) (m+h)
    (∫ x in V, f x) = ∑ y ∈ S, ∫ x in cube y m, χ (x-y) * V.indicator f x := by
  classical
  intro V
  obtain ⟨I, hI, he⟩ := localBlock_partitionIntegral m B χ hχ 0
    (show 0 < (3 : ℝ) ^ (m+h) by positivity) f hf
  let T := I.image (point (m-1))
  let J := fun y => ∫ x in cube y m, χ (x-y) * V.indicator f x
  have hgrid (y : Vec d) (hy : y ∈ T ∪ S) : OnGrid (m-1) y := by
    rcases Finset.mem_union.mp hy with ht | hs
    · obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp ht
      exact ⟨a, rfl⟩
    obtain ⟨x, hx, hxy⟩ := (hc.2.2.2.1 y).1 hs
    exact (((hc.2.1 x hx).1.2 y).1 hxy).1
  have hz (y : Vec d) (hy : y ∈ T ∪ S) (hn : y ∉ T ∨ y ∉ S) : J y = 0 := by
    have hg := hgrid y hy
    have hzero (x : Vec d) : χ (x-y) * V.indicator f x = 0 := by
      by_cases hx : x ∈ V
      · suffices χ (x-y) = 0 by rw [this, zero_mul]
        by_contra hne
        obtain ⟨hs, ht⟩ := small_support hχ y hne
        rcases hn with hn | hn
        · apply hn
          obtain ⟨a, rfl⟩ := hg
          exact Finset.mem_image.mpr ⟨a, (hI a).2 ⟨x, ht, hx⟩, rfl⟩
        exact hn (hc.2.2.2.2.1 y hg ⟨x, hs, hx⟩)
      rw [Set.indicator_of_notMem hx, mul_zero]
    simp only [J, hzero, integral_zero]
  calc
    _ = ∑ y ∈ T, J y := by
      rw [Finset.sum_image (point_injective (m-1)).injOn]
      exact he
    _ = ∑ y ∈ T ∪ S, J y :=
      Finset.sum_subset Finset.subset_union_left fun y hy hn => hz y hy (.inl hn)
    _ = _ := (Finset.sum_subset Finset.subset_union_right
      (fun y hy hn => hz y hy (.inr hn))).symm

private theorem scale_volume (m h : ℤ) (y : Vec d) :
    (volume (cube (0 : Vec d) (m+h))).toReal⁻¹ =
      (3 : ℝ) ^ (-(d : ℤ) * h) * (volume (cube y m)).toReal⁻¹ := by
  unfold cube
  rw [Classical.volume_openCube_side _ (by positivity),
    Classical.volume_openCube_side _ (by positivity),
    ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_ofReal (by positivity),
    ← zpow_natCast, ← zpow_natCast ((3 : ℝ) ^ m), ← zpow_mul, ← zpow_mul,
    ← zpow_neg, ← zpow_neg, ← zpow_add₀ (by norm_num : (3 : ℝ) ≠ 0)]
  congr 1
  ring

/-- Proposition 5.3, Step 1. The same full groups partition every integrable
density after extension by zero, with the exact ratio of volumes. -/
theorem partition (hc : GroupCover m h k l X S G)
    (B : ℝ) (χ : Vec d → ℝ) (hχ : isDirichletCellBump m B χ) :
    let V := cube (0 : Vec d) (m+h)
    ∀ f : Vec d → ℝ, IntegrableOn f V →
      volumeAverage V f = (3 : ℝ) ^ (-(d : ℤ) * h) *
        ∑ y ∈ S, volumeAverage (cube y m) (fun x => χ (x-y) * V.indicator f x) := by
  intro V f hf
  simp only [volumeAverage, V, integral_partition hc hχ f hf, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro y _
  rw [scale_volume m h y, mul_assoc]

end SpontaneousStochasticity.BlockExpansion.Localization
