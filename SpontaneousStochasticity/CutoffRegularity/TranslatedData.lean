module

public import SpontaneousStochasticity.CutoffRegularity.Translation
public import SpontaneousStochasticity.Holdercut.Finite
import SpontaneousStochasticity.Model.OmegaReg.Invariance

/-! # The translated cube, loads, and data in the cutoff estimates -/

public section

namespace SpontaneousStochasticity.CutoffRegularity

open Homogenization Set
open SpontaneousStochasticity.Classical SpontaneousStochasticity.Holdercut
open SpontaneousStochasticity.Gridholder Algsuperdiff.Section5.Support
open Algsuperdiff.StochasticProcess.Common.Regularity.Campanato
open Algsuperdiff.Frozen.Assumptions

variable {d : ℕ}

/-- The coordinates of a centre relative to the parent cube. -/
theorem cutoff_add_mem_openCube_iff (y x : Vec d) (m : ℤ) :
    x + y ∈ openCube y (3 ^ m) ↔ x ∈ openCubeSet (originCube d m) := by
  rw [← gridholder_cubeSetAt_eq_openCube, cubeSetAt_eq_translateSet, mem_translateSet_iff_sub_mem]
  rw [add_sub_cancel_right]

/-- Pullback preserves the paper's Euclidean seminorm of the divergence load. -/
theorem cutoff_dataSeminorm_pullback (y : Vec d) (m : ℤ) (g : Vec d → Vec d) :
    holdercutDataSeminorm (openCubeSet (originCube d m)) (fun x => g (x + y)) =
      holdercutDataSeminorm (openCube y (3 ^ m)) g := by
  refine le_antisymm ?_ ?_
  · simp only [holdercutDataSeminorm, iSup_le_iff]
    intro x hx z hz hne
    have hne' : x + y ≠ z + y := fun he => hne (add_right_cancel he)
    have hdist : euclideanDist (x + y) (z + y) = euclideanDist x z := by
      rw [euclideanDist, euclideanDist, add_sub_add_right_eq_sub]
    rw [← hdist]
    exact le_iSup_of_le (x + y) (le_iSup_of_le ((cutoff_add_mem_openCube_iff y x m).2 hx)
      (le_iSup_of_le (z + y) (le_iSup_of_le ((cutoff_add_mem_openCube_iff y z m).2 hz)
        (le_iSup_of_le hne' le_rfl))))
  · simp only [holdercutDataSeminorm, iSup_le_iff]
    intro x hx z hz hne
    have hx' : x - y ∈ openCubeSet (originCube d m) :=
      (cutoff_add_mem_openCube_iff y (x - y) m).1 (by simpa only [sub_add_cancel] using hx)
    have hz' : z - y ∈ openCubeSet (originCube d m) :=
      (cutoff_add_mem_openCube_iff y (z - y) m).1 (by simpa only [sub_add_cancel] using hz)
    have he : x - y ≠ z - y := fun h => hne (sub_left_injective h)
    have hdist : euclideanDist (x - y) (z - y) = euclideanDist x z := by
      rw [euclideanDist, euclideanDist, sub_sub_sub_cancel_right]
    refine le_iSup_of_le (x - y) (le_iSup_of_le hx' (le_iSup_of_le (z - y)
      (le_iSup_of_le hz' (le_iSup_of_le he ?_))))
    rw [sub_add_cancel, sub_add_cancel, hdist]

/-- Translation preserves the globally smooth boundary datum. -/
theorem cutoff_smooth_pullback {y : Vec d} {m : ℤ}
    {h : H1Function (openCube y (3 ^ m))} (hs : ContDiff ℝ (⊤ : ℕ∞) h.toFun) :
    ContDiff ℝ (⊤ : ℕ∞) (cutoffOriginPullback y m h).toFun := by
  have he : (cutoffOriginPullback y m h).toFun = fun x => h.toFun (x + y) :=
    funext (cutoffOriginPullback_toFun y m h)
  rw [he]
  exact hs.comp (contDiff_id.add contDiff_const)

/-- Membership of the original sample in the regularity carrier follows
from the positive translated entry of the finite-depth event. -/
theorem cutoff_mem_omegaReg_of_signed_translate {gamma : ℝ} {y : Vec d} {j : ShellSequence d}
    (hj : ShellField.translateSequence y j ∈ OmegaReg d gamma) : j ∈ OmegaReg d gamma :=
  (Model.omegaReg_translate_iff y j).1 hj

end SpontaneousStochasticity.CutoffRegularity
