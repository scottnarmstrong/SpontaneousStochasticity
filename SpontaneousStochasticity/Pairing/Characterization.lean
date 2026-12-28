module

public import SpontaneousStochasticity.Pairing.RandomScore
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! # On-cube readouts of the pairing score -/

public section

namespace SpontaneousStochasticity.Pairing

open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3 Algsuperdiff.Section4.Support
open Homogenization MeasureTheory Set
open scoped ENNReal

variable {d : ℕ} {Q U : Set (Vec d)}

/-- The compact-closure test and any of its ambient representatives give the
same cube average. -/
theorem localPairingObjective_eq_of_test_eqOn (hQ : MeasurableSet Q)
    (ν s : ℝ) (g : C(closure Q, ℝ)) (φ : Vec d → ℝ)
    (hφ : ∀ x : closure Q, g x = φ x.1) (u v : H1Function U) :
    localPairingObjective ν s Q g u v =
      ENNReal.ofReal ((ν / s) * |(volume Q).toReal⁻¹ *
        ∫ x in Q, φ x * vecDot (u.grad x) (v.grad x)|) := by
  classical
  unfold localPairingObjective
  congr 4
  apply setIntegral_congr_fun hQ
  intro x hx
  change pairingTestExtension g x * vecDot (u.grad x) (v.grad x) =
    φ x * vecDot (u.grad x) (v.grad x)
  rw [pairingTestExtension, dite_eq_left (subset_closure hx), hφ]

/-- The score is exactly the supremum written using ambient compactly supported
tests as in the paper. -/
theorem localPairingScore_eq_iSup_ambient (r : ℤ) (β ν s : ℝ) (z : Vec d)
    (k : PairingSkewField (openCube z ((3 : ℝ) ^ (r + 1)))) :
    let Q := openCube z ((3 : ℝ) ^ r)
    localPairingScore r β ν s z k =
      ⨆ (φ : {f // IsLocalPairingTest r Q f})
        (u : LocalPairingSolution r β ν s k) (v : LocalPairingSolution r β ν s (pairingAdjoint k)),
        ENNReal.ofReal ((ν / s) * |(volume Q).toReal⁻¹ *
          ∫ x in Q, φ.1 x * vecDot (u.1.1.grad x) (v.1.1.grad x)|) := by
  intro Q
  have hQ : MeasurableSet Q := MeasurableSet.pi (to_countable _) fun _ _ => measurableSet_Ioo
  apply le_antisymm
  · refine iSup_le fun g => iSup_le fun u => iSup_le fun v => ?_
    obtain ⟨φ, hφ, h⟩ := g.2
    rw [localPairingObjective_eq_of_test_eqOn hQ ν s g.1 φ h]
    exact le_iSup_of_le ⟨φ, hφ⟩ (le_iSup_of_le u (le_iSup_of_le v le_rfl))
  · refine iSup_le fun φ => iSup_le fun u => iSup_le fun v => ?_
    let g : C(closure Q, ℝ) := ⟨φ.1 ∘ Subtype.val, φ.2.1.continuous.comp continuous_subtype_val⟩
    rw [← localPairingObjective_eq_of_test_eqOn hQ ν s g φ.1 (fun _ => rfl)]
    exact le_iSup_of_le (⟨g, φ.1, φ.2, fun _ => rfl⟩ : localPairingTests r Q)
      (le_iSup_of_le u (le_iSup_of_le v le_rfl))

/-- The signed coefficient in the random solution class on the regularity
event is the genuine cutoff, in the same gauge. -/
theorem isLocalPairingSolution_randomCutoff_iff {gamma : ℝ} (hg : 0 < gamma) (r : ℤ) (β ν s : ℝ)
    (z : Vec d) (j : OmegaReg d gamma) (adjoint : Bool)
    (u : H1Function (openCube z ((3 : ℝ) ^ (r + 1)))) (F : Vec d → Vec d) :
    let U := openCube z ((3 : ℝ) ^ (r + 1))
    let k := pairingLocalCutoffField r z j.1
    IsLocalPairingSolution r β ν s (if adjoint then pairingAdjoint k else k) u F ↔
      ContinuousOn u.toFun (closure U) ∧ ContinuousOn F (closure U) ∧
        holderPairNorm r β s U u.toFun F ≤ 1 ∧
        IsDivFormWeakSolutionOn (fun x => ν • (1 : Mat d) +
          if adjoint then -Cutoff.cutoff r (Gauge.cutoffSampleOfOmegaReg hg j) x
          else Cutoff.cutoff r (Gauge.cutoffSampleOfOmegaReg hg j) x) U u F := by
  classical
  intro U k
  have hU : MeasurableSet U := MeasurableSet.pi (to_countable _) fun _ _ => measurableSet_Ioo
  have he (x : Vec d) (hx : x ∈ U) :
      pairingSkewExtension (if adjoint then pairingAdjoint k else k) x =
        if adjoint then -Cutoff.cutoff r (Gauge.cutoffSampleOfOmegaReg hg j) x
        else Cutoff.cutoff r (Gauge.cutoffSampleOfOmegaReg hg j) x := by
    rw [pairingSkewExtension, dite_eq_left (subset_closure hx)]
    have hk := pairingLocalCutoffField_apply_omegaReg hg r z j ⟨x, subset_closure hx⟩
    cases adjoint <;> simpa [k, pairingAdjoint] using hk
  unfold IsLocalPairingSolution
  refine and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ => ?_
  have hi (w : H10Function U) :
      (∫ x in U, vecDot (matVecMul (ν • (1 : Mat d) +
        pairingSkewExtension (if adjoint then pairingAdjoint k else k) x) (u.grad x))
          (w.toH1Function.grad x)) =
      ∫ x in U, vecDot (matVecMul (ν • (1 : Mat d) +
        if adjoint then -Cutoff.cutoff r (Gauge.cutoffSampleOfOmegaReg hg j) x
        else Cutoff.cutoff r (Gauge.cutoffSampleOfOmegaReg hg j) x) (u.grad x))
          (w.toH1Function.grad x) :=
    setIntegral_congr_fun hU fun x hx => by rw [he x hx]
  exact ⟨fun h w => (hi w).symm.trans (h w), fun h w => (hi w).trans (h w)⟩

end SpontaneousStochasticity.Pairing
