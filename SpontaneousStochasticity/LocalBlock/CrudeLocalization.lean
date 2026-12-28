module

public import SpontaneousStochasticity.LocalBlock.FinePairing
public import SpontaneousStochasticity.LocalBlock.PartitionIntegral
import SpontaneousStochasticity.LocalBlock.TestProduct
import SpontaneousStochasticity.Pairing.Characterization
import SpontaneousStochasticity.Pairing.Law
import SpontaneousStochasticity.Classical.CubeGeometry

/-! # Pointwise localization of the top score into fine pairing pieces -/

public section

namespace SpontaneousStochasticity.LocalBlock

open MeasureTheory Homogenization
open Algsuperdiff.Section3.Cutoff Algsuperdiff.Section4.Support
open Interfaces.Blocksetup Interfaces.Dirmean Pairing PairingScaling
open scoped ENNReal

private theorem localBlock_translateBump_support {d : ℕ} (m : ℤ)
    (C : ℝ) (ψ : Vec d → ℝ) (hψ : isDirichletCellBump m C ψ) (z : Vec d) :
    tsupport (fun x => ψ (x - z)) ⊆ openCube z ((3 : ℝ) ^ m) := by
  intro x hx
  have hc : Continuous (fun x : Vec d => x - z) := continuous_id.sub continuous_const
  have hxs := (tsupport_comp_subset_preimage (f := fun x : Vec d => x - z) ψ hc) hx
  have ht := hψ.2.2.1 hxs
  apply Set.mem_pi.2
  intro i hi
  have hti := Set.mem_pi.1 ht i hi
  change 0 - (2 / 3 * (3 : ℝ) ^ m) / 2 < x i - z i ∧
    x i - z i < 0 + (2 / 3 * (3 : ℝ) ^ m) / 2 at hti
  change z i - (3 : ℝ) ^ m / 2 < x i ∧ x i < z i + (3 : ℝ) ^ m / 2
  have hm : 0 < (3 : ℝ) ^ m := by positivity
  exact ⟨by linarith only [hti.1, hm], by linarith only [hti.2, hm]⟩

private theorem localBlock_fineParent_subset {d : ℕ} {a L : ℝ} (ha : 0 < a) (hL : a * 2 ≤ L)
    {z y : Vec d} (h : (openCube y a ∩ openCube z L).Nonempty) :
    openCube y (3 * a) ⊆ openCube z (3 * L) := by
  have hL₀ : 0 < L := lt_of_lt_of_le (by positivity) hL
  obtain ⟨x, hxy, hxz⟩ := h
  intro w hw
  rw [Classical.openCube_eq_supBall _ (by positivity)] at hw ⊢
  rw [Classical.openCube_eq_supBall _ ha] at hxy
  rw [Classical.openCube_eq_supBall _ hL₀] at hxz
  simp only [Metric.mem_ball] at *
  have ht := (dist_triangle w y z).trans (add_le_add_right (dist_triangle y x z) _)
  rw [dist_comm y x] at ht
  linarith only [ht, hw, hxy, hxz, hL]

private theorem localBlock_bound_three_multipliers {x b s y : ℝ} {S : ℝ≥0∞}
    {U V : ℝ≥0∞} (hs : 0 ≤ s) (hb : 0 ≤ b) (hx : x ≤ max y 0)
    (hu : U.toReal ≤ b) (hv : V.toReal ≤ b) :
    x * s * U.toReal * V.toReal * S.toReal ≤ max y 0 * s * b ^ 2 * S.toReal := by
  calc
    _ ≤ max y 0 * s * b * b * S.toReal :=
      mul_le_mul_of_nonneg_right (mul_le_mul
        (mul_le_mul (mul_le_mul_of_nonneg_right hx hs) hu ENNReal.toReal_nonneg (by positivity))
        hv ENNReal.toReal_nonneg (by positivity)) ENNReal.toReal_nonneg
    _ = _ := by ring

end SpontaneousStochasticity.LocalBlock
