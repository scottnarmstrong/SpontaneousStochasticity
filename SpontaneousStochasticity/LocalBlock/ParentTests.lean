module

public import SpontaneousStochasticity.LocalBlock.CenteredTest
public import SpontaneousStochasticity.LocalBlock.AssignmentIndex
public import SpontaneousStochasticity.Classical.CubeGeometry
public import SpontaneousStochasticity.Pairing.Law
public import SpontaneousStochasticity.LocalBlock.FinitePartition
import all SpontaneousStochasticity.LocalBlock.CrudeLocalization
import SpontaneousStochasticity.LocalBlock.TestProduct
import SpontaneousStochasticity.Classical.CubeGeometry

/-! # Test sizes and support geometry for the assigned child partition -/

public section

namespace SpontaneousStochasticity.LocalBlock

open MeasureTheory Homogenization
open Interfaces.Dirmean Pairing PairingScaling
open scoped ENNReal

/-- The child's translated bump has the same scaled norm and its
support lies strictly inside the child cube. -/
theorem localBlock_childBump_test {d : ℕ} (m k : ℤ) (hk : 0 ≤ k)
    (C : ℝ) (ψ : Vec d → ℝ) (hψ : isDirichletCellBump (m + k) C ψ) (y : Vec d) :
    let ψy (x : Vec d) := ψ (x - y)
    ContDiff ℝ 1 ψy ∧ HasCompactSupport ψy ∧ tsupport ψy ⊆ openCube y ((3 : ℝ) ^ (m + k)) ∧
      pairingTestSize m ψy ≤ ENNReal.ofReal C := by
  intro ψy
  have hc : ContDiff ℝ 1 ψ := hψ.1.of_le (by simp)
  have hc' : ContDiff ℝ 1 ψy := hc.comp (contDiff_id.sub contDiff_const)
  have hs : HasCompactSupport ψy := by
    have hh := hψ.2.1.comp_homeomorph (Homeomorph.subRight y)
    exact hh
  have hsize : pairingTestSize (m + k) ψ ≤ ENNReal.ofReal C := by
    simpa only [pairingTestSize, euclideanNorm_eq_norm_ofVec] using hψ.2.2.2.2.2
  refine ⟨hc', hs, localBlock_translateBump_support (m + k) C ψ hψ y, ?_⟩
  rw [show ψy = (fun x => ψ (x - y)) from rfl, localBlock_pairingTestSize_translate m ψ hc y]
  refine le_trans ?_ hsize
  unfold pairingTestSize
  exact add_le_add_right (mul_le_mul_left (ENNReal.ofReal_le_ofReal
    (zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 3) (by omega : m ≤ m + k))) _) _

/-- A fine cube that sees the original top test has its whole fine
pairing window inside the top equation cube, also for exterior groups. -/
theorem localBlock_topTest_fineWindow_subset {d : ℕ} (m h : ℤ) (hh : 1 ≤ h)
    (x : Vec d) (t : Vec d → ℝ) (ht : tsupport t ⊆ openCube 0 ((3 : ℝ) ^ (m + h)))
    (hmeet : (openCube x ((3 : ℝ) ^ m) ∩ tsupport t).Nonempty) :
    openCube x ((3 : ℝ) ^ (m + 1)) ⊆ openCube 0 ((3 : ℝ) ^ (m + h + 1)) := by
  have hm : 0 < (3 : ℝ) ^ m := by positivity
  have hs : (3 : ℝ) ^ m * 2 ≤ (3 : ℝ) ^ (m + h) := by
    rw [zpow_add₀ (by norm_num : (3 : ℝ) ≠ 0)]
    exact mul_le_mul_of_nonneg_left ((by norm_num : (2 : ℝ) ≤ 3).trans
      (by simpa only [zpow_one] using zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 3) hh)) hm.le
  have h := localBlock_fineParent_subset hm hs (hmeet.mono (Set.inter_subset_inter_right _ ht))
  simpa only [zpow_add_one₀ (by norm_num : (3 : ℝ) ≠ 0), mul_comm (3 : ℝ)] using h

/-- A child bump supported within one child side of its assigned
center stays within one parent side of the parent center. -/
theorem localBlock_childSupport_parentRadius {d : ℕ} [NeZero d] (m k k1 : ℤ)
    (hk1 : 0 ≤ k1) (y z : Vec d)
    (hZ : ∀ i, z i - (3 : ℝ) ^ (m + k + k1) / 2 ≤ y i ∧
      y i ≤ z i + (3 : ℝ) ^ (m + k + k1) / 2)
    (C : ℝ) (ψ : Vec d → ℝ) (hψ : isDirichletCellBump (m + k) C ψ) :
    ∀ x ∈ tsupport (fun x => ψ (x - y)), ‖x - z‖ ≤ (3 : ℝ) ^ (m + k + k1) := by
  intro x hx
  have hQ := localBlock_translateBump_support (m + k) C ψ hψ y hx
  let r := (3 : ℝ) ^ (m + k)
  let R := (3 : ℝ) ^ (m + k + k1)
  have hR : 0 ≤ R := by dsimp only [R]; positivity
  have hr : r ≤ R := zpow_le_zpow_right₀ (by norm_num) (by omega)
  apply (pi_norm_le_iff_of_nonneg hR).2
  intro i
  rw [Real.norm_eq_abs]
  have hi := Set.mem_pi.1 hQ i (Set.mem_univ _)
  have hz := hZ i
  change y i - r / 2 < x i ∧ x i < y i + r / 2 at hi
  change z i - R / 2 ≤ y i ∧ y i ≤ z i + R / 2 at hz
  change |x i - z i| ≤ R
  rw [abs_le]
  exact ⟨by linarith only [hi.1, hz.1, hr], by linarith only [hi.2, hz.2, hr]⟩

end SpontaneousStochasticity.LocalBlock
