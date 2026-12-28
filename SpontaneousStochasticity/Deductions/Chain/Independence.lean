module

public import SpontaneousStochasticity.Deductions.Chain.Events
import SpontaneousStochasticity.Shell.WindowIndependence
import Algsuperdiff.Section3.Cutoff.LowerShellRange

/-! # Independence of a shell failure from the remote prefix -/

@[expose] public section

namespace SpontaneousStochasticity.Deductions.Chain

open Homogenization Homogenization.Book.Ch02 MeasureTheory ProbabilityTheory Set
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3 Algsuperdiff.Section5.Support
open SpontaneousStochasticity.CoarseObservables SpontaneousStochasticity.Chain

noncomputable section

variable {d : ℕ} {γ cstar : ℝ} {P : ProbabilityMeasure (ShellSequence d)}

private theorem index_mono {I J : Set ℤ} (h : I ⊆ J) :
    Cutoff.shellIndexSigma (d := d) I ≤ Cutoff.shellIndexSigma J := by
  exact iSup_le fun n => iSup_le fun hn => le_iSup_of_le n (le_iSup_of_le (h hn) le_rfl)

/-- The probability factors even when the remote prefix involves all shells.
First remove the other shell blocks jointly, then use spatial separation on
 the selected block. -/
theorem remote_independence (hP : ShellLaw d γ cstar P) (ν : Ioi (0 : ℝ))
    (reg a ε : ℝ) (e : Vec d) (he : euclideanNorm e = 1) (k n : ℕ) :
    P.toMeasure (bad hP ν reg a ε e k n ∩ clear (bad hP ν reg a ε e) (k - reach d n)) =
      P.toMeasure (bad hP ν reg a ε e k n) *
        P.toMeasure (clear (bad hP ν reg a ε e) (k - reach d n)) := by
  let B := bad hP ν reg a ε e
  let l := k - reach d n
  let U (i : ℕ) := closedCubeAt (chainCenter e i) (n : ℤ)
  let W := ⋃ i < l, U i
  let G := ⋂ i < l, (B i n)ᶜ
  let H := ⋂ i < l, ⋂ m, ⋂ _ : m ≠ n, (B i m)ᶜ
  have hclear : clear B l = G ∩ H := by
    ext w
    simp only [clear, mem_ofPred_eq, G, H, mem_inter_iff, mem_iInter, mem_compl_iff]
    constructor
    · intro h
      exact ⟨fun i hi => h i hi n, fun i hi m _ => h i hi m⟩
    · rintro ⟨hG, hH⟩ i hi m
      by_cases hm : m = n
      · simpa only [hm] using hG i hi
      · exact hH i hi m hm
  have hGidx : MeasurableSet[Cutoff.shellIndexSigma (block n)] G :=
    MeasurableSet.iInter fun i => MeasurableSet.iInter fun _ : i < l =>
      (bad_index hP ν reg a ε e i n).compl
  have hHidx : MeasurableSet[Cutoff.shellIndexSigma (block n)ᶜ] H := by
    refine MeasurableSet.iInter fun i => MeasurableSet.iInter fun _ : i < l =>
      MeasurableSet.iInter fun m => MeasurableSet.iInter fun hm : m ≠ n => ?_
    exact index_mono (Set.disjoint_left.mp (block_disjoint hm)) _
      (bad_index hP ν reg a ε e i m).compl
  have hBidx := bad_index hP ν reg a ε e k n
  have hidx := (Indep_iff _ _ _).mp
    (Cutoff.indep_shellIndexSigma_of_disjoint (cutoffABKModel P hP ν)
      (disjoint_compl_right : Disjoint (block n) (block n)ᶜ))
  have hU (i : ℕ) : MeasurableSet (U i) := by
    dsimp only [U]
    rw [closedCubeAt_eq_closedBall]
    exact Metric.isClosed_closedBall.measurableSet
  have hW : MeasurableSet W := MeasurableSet.iUnion fun i => MeasurableSet.iUnion fun _ : i < l => hU i
  have hGlocal : MeasurableSet[Cutoff.lowerShellLocalSigma (n : ℤ) W] G := by
    refine MeasurableSet.iInter fun i => MeasurableSet.iInter fun hi : i < l => ?_
    have hs : U i ⊆ W := fun _ hx => mem_iUnion₂.mpr ⟨i, hi, hx⟩
    exact Provider.BadEvents.lowerShellLocalSigma_mono le_rfl hs _
      (bad_local hP ν reg a ε e i n).compl
  have hsep : ∀ ⦃x y : Vec d⦄, x ∈ U k → y ∈ W →
      Real.sqrt d * (3 : ℝ) ^ (n : ℤ) ≤ vecNorm (x-y) := by
    intro x y hx hy
    obtain ⟨i, hi, hy⟩ := mem_iUnion₂.mp hy
    have hik : i + reach d n ≤ k := by dsimp [l] at hi; omega
    have hcast : (i : ℝ) + reach d n ≤ k := by exact_mod_cast hik
    have hr : 16 * Real.sqrt d * (3 : ℝ)^n ≤ reach d n := Nat.le_ceil _
    apply chainCube_separated e he (n : ℤ) rfl _ hx hy
    rw [abs_of_nonneg (by linarith : 0 ≤ (k : ℝ)/8 - i/8), zpow_natCast]
    linarith only [hcast, hr]
  have hsp := (Indep_iff _ _ _).mp
    (Cutoff.indep_lowerShellLocalSigma_of_cutoff_separation (cutoffABKModel P hP ν)
      (n : ℤ) (hU k) hW hsep)
  change P.toMeasure (B k n ∩ clear B l) = _
  rw [hclear, ← inter_assoc]
  calc
    _ = P.toMeasure (B k n ∩ G) * P.toMeasure H := hidx _ _ (hBidx.inter hGidx) hHidx
    _ = (P.toMeasure (B k n) * P.toMeasure G) * P.toMeasure H :=
      congrArg (· * P.toMeasure H) (hsp _ _ (bad_local hP ν reg a ε e k n) hGlocal)
    _ = _ := by
      rw [mul_assoc]
      exact congrArg (P.toMeasure (B k n) * ·) (hidx _ _ hGidx hHidx).symm

end
end SpontaneousStochasticity.Deductions.Chain
