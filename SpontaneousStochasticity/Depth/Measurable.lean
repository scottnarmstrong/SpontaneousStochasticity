module

public import SpontaneousStochasticity.CutoffRegularity.LocalDepth
import SpontaneousStochasticity.Depth.Closed
import SpontaneousStochasticity.Depth.Summability
import SpontaneousStochasticity.Depth.Sublevel
import SpontaneousStochasticity.CoarseObservables.LocalCutoffProperties

/-! # Measurability in the lower-shell sigma algebra on the test cube -/

public section

namespace SpontaneousStochasticity.Depth

open Homogenization MeasureTheory Set CutoffRegularity
open SpontaneousStochasticity.Classical

variable {d : ℕ} [NeZero d] {gamma cstar : ℝ} {P : ProbabilityMeasure (ShellSequence d)}

/-- The local depth is measurable with respect to the evaluations of shells
at and below the cutoff inside the cube. -/
theorem measurable_localCutoffDepth (hP : ShellLaw d gamma cstar P)
    (nu : {v : ℝ // 0 < v}) {alpha Creg : ℝ} (hα : 0 < alpha) (hα1 : alpha ≤ 1)
    (hC : 0 ≤ Creg) (j m : ℤ) (y : Vec d) :
    @Measurable (ShellSequence d) ℕ∞ (Shell.lowerSigma m (openCube y (3 ^ j))) _
      (localCutoffDepth hP nu alpha Creg j m y) := by
  let Q := openCube y (3 ^ j)
  let : MeasurableSpace (ShellSequence d) := Shell.lowerSigma m Q
  let : CompactSpace (closure Q) := isCompact_iff_compactSpace.1 (localDepth_isCompact_closure j y)
  have hy : y ∈ Q := by
    change y ∈ openCube y (3 ^ j)
    rw [openCube_eq_supBall _ (by positivity)]
    exact Metric.mem_ball_self (by positivity)
  have hcut := CoarseObservables.measurable_localCutoff ⟨y, hy⟩ m
  let D := localCutoffDepth hP nu alpha Creg j m y
  have hsub (N : ℕ) : MeasurableSet (D ⁻¹' Iic (N : ℕ∞)) := by
    by_cases hN : 0 < N
    · have hclosed := isClosed_localDepthAdmissible j y nu.2
        (s := (effectiveDiffusivity P hP j nu : ℝ)) (Creg := Creg) hα N hN
      refine (MeasurableSet.inter (measurableSet_localDepth_summable j m y)
        (hcut hclosed.measurableSet)).congr ?_
      ext ω
      change (_ ∧ ((∀ x, _) ∧ _)) ↔ localCutoffDepth hP nu alpha Creg j m y ω ≤ (N : ℕ∞)
      have hiff := localCutoffDepth_le_coe_iff hP nu alpha Creg j m y ω N hα1 hC
      dsimp only at hiff
      rw [hiff]
      simp [CoarseObservables.localCutoff_skew, hN, Q]
    · have he : localCutoffDepth hP nu alpha Creg j m y ⁻¹' Iic (N : ℕ∞) = ∅ := by
        ext ω
        change localCutoffDepth hP nu alpha Creg j m y ω ≤ (N : ℕ∞) ↔ False
        have hiff := localCutoffDepth_le_coe_iff hP nu alpha Creg j m y ω N hα1 hC
        dsimp only at hiff
        rw [hiff]
        simp only [hN, false_and, and_false]
      rw [he]
      exact MeasurableSet.empty
  apply ENat.measurable_iff.mpr
  intro N
  cases N with
  | zero =>
    refine (hsub 0).congr ?_
    ext ω
    change D ω ≤ (0 : ℕ∞) ↔ D ω = (0 : ℕ∞)
    exact le_zero_iff
  | succ N =>
    refine ((hsub (N + 1)).diff (hsub N)).congr ?_
    ext ω
    change D ω ≤ ((N + 1 : ℕ) : ℕ∞) ∧ ¬ D ω ≤ (N : ℕ∞) ↔
      D ω = ((N + 1 : ℕ) : ℕ∞)
    generalize D ω = k
    induction k using ENat.recTopCoe with
    | top => simp only [top_le_iff, ENat.natCast_ne_top, ENat.top_ne_natCast, false_and]
    | coe k =>
      simp only [Nat.cast_le, Nat.cast_inj]
      omega

end SpontaneousStochasticity.Depth
