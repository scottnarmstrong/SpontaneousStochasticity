module

public import SpontaneousStochasticity.Chain.LevelEvents
public import SpontaneousStochasticity.Deductions.Chain.Weights
public import SpontaneousStochasticity.Deductions.Chain.Recurrence
import SpontaneousStochasticity.Chain.ShellContainment

/-! # Local failures at the individual cubes and shell levels -/

@[expose] public section

namespace SpontaneousStochasticity.Deductions.Chain

open Homogenization Homogenization.Book.Ch02 MeasureTheory ProbabilityTheory Set Gauss
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3 Algsuperdiff.Section5.Support
open SpontaneousStochasticity.CoarseObservables SpontaneousStochasticity.Localexit
open SpontaneousStochasticity.Chain
open scoped ENNReal

noncomputable section

variable {d : ℕ} {γ cstar : ℝ} {P : ProbabilityMeasure (ShellSequence d)}

/-- The derivative failure on the unit cube, including the low-shell test at zero. -/
def bad (hP : ShellLaw d γ cstar P) (ν : Ioi (0 : ℝ))
    (reg a ε : ℝ) (e : Vec d) (i n : ℕ) : Set (ShellSequence d) :=
  if n = 0 then chainLevelZeroBad hP ν reg a ε e i else
    {w | a * ε * (Real.sqrt γ)⁻¹ * (3 : ℝ) ^ (-(n : ℝ) / 8) <
      localexitShellSize (chainCenter e i) (w (n : ℤ))}

/-- The block of shell indices that determines one test. -/
def block (n : ℕ) : Set ℤ := if n = 0 then Iic 0 else {(n : ℤ)}

theorem block_disjoint {n m : ℕ} (h : n ≠ m) : Disjoint (block n) (block m) := by
  unfold block
  split_ifs with hn hm hm
  · exact (h (hn.trans hm.symm)).elim
  · rw [Set.disjoint_singleton_right]
    simpa using hm
  · rw [Set.disjoint_singleton_left]
    simpa using hn
  · simpa using h

theorem bad_index (hP : ShellLaw d γ cstar P) (ν : Ioi (0 : ℝ))
    (reg a ε : ℝ) (e : Vec d) (i n : ℕ) :
    MeasurableSet[Cutoff.shellIndexSigma (block n)] (bad hP ν reg a ε e i n) := by
  by_cases hn : n = 0
  · subst n
    exact Cutoff.lowerShellLocalSigma_le_shellIndexSigma_Iic _ _ _
      (measurableSet_chainLevelZeroBad_local hP ν reg a ε e i)
  · simp only [bad, ite_eq_right hn]
    exact measurableSet_lt measurable_const ((measurable_localexitShellSize _).comp
      (Cutoff.measurable_shellCoordinate_shellIndexSigma (by simp [block, hn])))

theorem bad_local (hP : ShellLaw d γ cstar P) (ν : Ioi (0 : ℝ))
    (reg a ε : ℝ) (e : Vec d) (i n : ℕ) :
    MeasurableSet[Cutoff.lowerShellLocalSigma (n : ℤ)
      (closedCubeAt (chainCenter e i) (n : ℤ))] (bad hP ν reg a ε e i n) := by
  by_cases hn : n = 0
  · subst n
    simpa [bad] using measurableSet_chainLevelZeroBad_local hP ν reg a ε e i
  · simp only [bad, ite_eq_right hn]
    have hs : closedCubeAt (chainCenter e i) 0 ⊆ closedCubeAt (chainCenter e i) (n : ℤ) := by
      rw [closedCubeAt_eq_closedBall, closedCubeAt_eq_closedBall, zpow_zero, zpow_natCast]
      apply Metric.closedBall_subset_closedBall
      have h : (1 : ℝ) ≤ 3^n := one_le_pow₀ (by norm_num)
      linarith
    have hl := (measurable_localexitShellSize_lihLocalSigma (chainCenter e i)).comp
      (Cutoff.measurable_lowerShellLocal_coordinate (n : ℤ) (closedCubeAt (chainCenter e i) 0) 0)
    have hm : MeasurableSet[Cutoff.lowerShellLocalSigma (n : ℤ)
      (closedCubeAt (chainCenter e i) 0)]
      {w : ShellSequence d | a * ε * (Real.sqrt γ)⁻¹ * (3 : ℝ) ^ (-(n : ℝ) / 8) <
        localexitShellSize (chainCenter e i) (w (n : ℤ))} :=
      measurableSet_lt measurable_const (by simpa only [Nat.cast_zero, sub_zero, Function.comp_def] using hl)
    exact Provider.BadEvents.lowerShellLocalSigma_mono le_rfl hs _ hm

theorem clear_comparison (hP : ShellLaw d γ cstar P) (ν : Ioi (0 : ℝ))
    (reg a inj ε : ℝ) (e : Vec d) (N : ℕ)
    (ha : (∑' n : ℕ, ENNReal.ofReal (a * (ε * (Real.sqrt γ)⁻¹) * (3 : ℝ) ^ (-(n : ℝ) / 8))) =
      ENNReal.ofReal (inj * (ε * (Real.sqrt γ)⁻¹))) :
    clear (bad hP ν reg a ε e) N ⊆
      ⋂ i < N, localexitComparisonEvent hP ν reg inj (chainCenter e i) ε := by
  intro w hw
  simp only [mem_iInter]
  intro i hi
  have hz := hw i hi 0
  change w ∉ chainLevelZeroBad hP ν reg a ε e i at hz
  simp only [chainLevelZeroBad, mem_union, mem_compl_iff, not_or, not_not,
    mem_ofPred_eq, not_lt] at hz
  refine ⟨hz.1, ?_⟩
  change localexitShellSum (chainCenter e i) w ≤ _
  rw [localexitShellSum, show inj * ε * (Real.sqrt γ)⁻¹ = inj * (ε * (Real.sqrt γ)⁻¹) by ring, ← ha]
  apply ENNReal.tsum_le_tsum
  intro n
  apply ENNReal.ofReal_le_ofReal
  rw [← mul_assoc]
  by_cases hn : n = 0
  · subst n
    simpa using hz.2
  · have h := hw i hi n
    simpa only [bad, ite_eq_right hn, mem_ofPred_eq, not_lt] using h

end
end SpontaneousStochasticity.Deductions.Chain
