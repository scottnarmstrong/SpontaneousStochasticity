module

public import SpontaneousStochasticity.Pairing.Energy
public import SpontaneousStochasticity.Pairing.ObjectiveBound
import Algsuperdiff.StochasticProcess.Common.Regularity.Freezing.LocalContrast

/-! # A quadratic bound for the pairing supremum -/

public section

namespace SpontaneousStochasticity.Pairing

open Algsuperdiff.StochasticProcess.Common.Regularity.Freezing
open Homogenization Set
open scoped ENNReal

variable {d : ℕ}

private theorem pairingAdjoint_applyMat_norm {U : Set (Vec d)} (k : PairingSkewField U)
    (x : closure U) :
    ‖HilbertVec.applyMat ((pairingAdjoint k).1 x)‖ = ‖HilbertVec.applyMat (k.1 x)‖ := by
  change ‖matrixToHilbertOperator (-k.1 x)‖ = ‖matrixToHilbertOperator (k.1 x)‖
  rw [map_neg, norm_neg]

/-- Every admissible fixed-test supremum obeys the quadratic bound of §4.
The constant is uniform in the center and the two solution/load pairs. -/
theorem exists_localPairing_fixedTest_bound (r : ℤ) {β ν s : ℝ}
    (hβ₀ : 0 ≤ β) (hβ : β < 1 / 2) (hν : 0 < ν) (hs : 0 < s) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (z : Vec d),
      let U := openCube z ((3 : ℝ) ^ (r + 1))
      ∀ (k : PairingSkewField U) (B : ℝ), 0 ≤ B →
        (∀ x : closure U, ‖HilbertVec.applyMat (k.1 x)‖ ≤ B) →
        ∀ φ : localPairingTests r (openCube z ((3 : ℝ) ^ r)),
          localPairingFixedTest r β ν s z k φ.1 ≤ ENNReal.ofReal (C * (1 + B) ^ 2) := by
  obtain ⟨G, hG, hE⟩ := exists_localPairing_gradient_bound (d := d) r hβ₀ hβ hν hs
  let V := (((3 : ℝ) ^ r) ^ d)⁻¹
  let C := (ν / s) * V * G ^ 2
  have hC : 0 ≤ C := by dsimp [C, V]; positivity
  refine ⟨C, hC, fun z k B hB hk φ => ?_⟩
  refine iSup_le fun u => iSup_le fun v => ?_
  have hu := hE z k B hB hk u.2
  have hv := hE z (pairingAdjoint k) B hB (fun x => pairingAdjoint_applyMat_norm k x ▸ hk x) v.2
  refine (localPairingObjective_le_gradNorms r ν s hν.le hs z φ u.1.1 v.1.1).trans ?_
  apply ENNReal.ofReal_le_ofReal
  calc
    _ ≤ (ν / s) * V * (G * (1 + B)) * (G * (1 + B)) := by gcongr
    _ = _ := by dsimp [C]; ring

/-- The score is bounded by the same quadratic majorant after taking all tests. -/
theorem exists_localPairing_score_bound (r : ℤ) {β ν s : ℝ}
    (hβ₀ : 0 ≤ β) (hβ : β < 1 / 2) (hν : 0 < ν) (hs : 0 < s) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (z : Vec d),
      let U := openCube z ((3 : ℝ) ^ (r + 1))
      ∀ (k : PairingSkewField U) (B : ℝ), 0 ≤ B →
        (∀ x : closure U, ‖HilbertVec.applyMat (k.1 x)‖ ≤ B) →
        localPairingScore r β ν s z k ≤ ENNReal.ofReal (C * (1 + B) ^ 2) := by
  obtain ⟨C, hC, h⟩ := exists_localPairing_fixedTest_bound (d := d) r hβ₀ hβ hν hs
  exact ⟨C, hC, fun z k B hB hk => iSup_le (h z k B hB hk)⟩

end SpontaneousStochasticity.Pairing
