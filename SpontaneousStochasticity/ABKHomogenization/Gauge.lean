module

public import SpontaneousStochasticity.Statements.Defs.AnchoredStream
public import Algsuperdiff.Section5.Field.FreezingRadius
public import Algsuperdiff.Section4.Support.Dirichlet
import Algsuperdiff.Section4.Provider.ExcessDecay.AntisymmetricShift

/-! # The ABK normalization and the anchored stream

The ABK stream subtracts every shell's value at the origin. Its nonpositive
shells therefore differ from the anchored field by the value of the zeroth
cutoff at the origin.
-/

public section

namespace SpontaneousStochasticity.ABKHomogenization

open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3.Cutoff
open Algsuperdiff.Section4.Support Algsuperdiff.Section4.Provider.ExcessDecay
open Algsuperdiff.Section5.Field Homogenization
open scoped Matrix.Norms.Elementwise

variable {d : ℕ} {gamma : ℝ}

private theorem gauge_tsum_matrix_apply {f : ℕ → Mat d} (hs : ∀ i k, Summable (fun n => f n i k))
    (i k : Fin d) : (∑' n, f n) i k = ∑' n, f n i k := by
  have hr : ∀ i, Summable (fun n => f n i) := fun i => Pi.summable.mpr (hs i)
  exact (congrFun (Pi.tsum_apply (Pi.summable.mpr hr) (x := i)) k).trans (Pi.tsum_apply (hr i))

private theorem gauge_cutoff_zero_apply (omega : CutoffSample d) (x : Vec d) (i k : Fin d) :
    (∑' n : ℕ, omega.1 (-(n : ℤ)) x) i k = cutoff 0 omega x i k := by
  obtain ⟨ell, hx⟩ := exists_nat_mem_openOriginCube x
  rw [gauge_tsum_matrix_apply, cutoff_apply_entry]
  · simp only [zero_sub]
  · intro j l
    refine (summable_localCubeControl_descending omega ell 0).of_norm_bounded fun n => ?_
    simpa only [Real.norm_eq_abs, zero_sub] using
      abs_entry_le_localCubeControl (ell : ℤ) (omega.1 (-(n : ℤ))) hx j l

/-- On a common sample, the two full streams differ by a fixed skew matrix. -/
theorem anchoredStream_eq_abk_add_cutoff_at_origin
    (hg : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32) (omega : FullSample d gamma)
    (hreg : omega.1.1 ∈ OmegaReg d gamma) (x : Vec d) :
    anchoredStream hg ⟨omega.1.1, hreg⟩ x = streamField omega x + cutoff 0 omega.1 0 := by
  ext i k
  rw [anchoredStream, Matrix.add_apply, Matrix.add_apply, gauge_cutoff_zero_apply,
    streamField_eq_cutoff_add_upperTail omega 0, gauge_tsum_matrix_apply]
  · simp only [zero_add]
    have h (n : ℕ) : (n : ℤ) + 1 = 1 + (n : ℤ) := add_comm _ _
    simp only [Matrix.sub_apply, h]
    ring
  · intro j l
    simpa only [Matrix.sub_apply, add_comm (1 : ℤ) _, zero_add] using
      summable_streamIncrement_ascending omega 1 x j l

/-- The constant difference between the streams disappears from the weak
equation, for every load and solution on the same sample. -/
theorem anchoredStream_weakSolution_iff_abk
    (hg : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32) (omega : FullSample d gamma)
    (hreg : omega.1.1 ∈ OmegaReg d gamma) (nu : ℝ) {U : Set (Vec d)}
    (u : H1Function U) (g : Vec d → Vec d) :
    IsDivFormWeakSolutionOn
        (fun x => nu • (1 : Mat d) + anchoredStream hg ⟨omega.1.1, hreg⟩ x) U u g ↔
      IsDivFormWeakSolutionOn (streamCoefficient nu omega) U u g := by
  have hs : matTranspose (cutoff 0 omega.1 0) = -cutoff 0 omega.1 0 := cutoff_skew 0 omega.1 0
  have he : streamCoefficient nu omega =
      fun x => (nu • (1 : Mat d) + anchoredStream hg ⟨omega.1.1, hreg⟩ x) -
        cutoff 0 omega.1 0 := by
    funext x
    rw [anchoredStream_eq_abk_add_cutoff_at_origin, ← add_assoc, add_sub_cancel_right]
    rfl
  rw [he]
  exact (isDivFormWeakSolutionOn_sub_const_of_skew_iff hs).symm

end SpontaneousStochasticity.ABKHomogenization
