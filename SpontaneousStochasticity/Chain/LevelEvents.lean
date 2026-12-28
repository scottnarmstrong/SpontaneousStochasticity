module

public import SpontaneousStochasticity.Chain.Separation
public import SpontaneousStochasticity.Chain.ShellSize
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
import SpontaneousStochasticity.Localexit.ComparisonTail
import SpontaneousStochasticity.Shell.WindowIndependence
import Algsuperdiff.Section3.Provider.BadEvents.LambdaLocal
import Algsuperdiff.Section5.Support.SolutionSelector
import Algsuperdiff.Section5.Support.ZeroTraceSupNorm

/-! # Local failure events at each level of the comparison chain -/

public section

namespace SpontaneousStochasticity.Chain

open Homogenization Homogenization.Book.Ch02 MeasureTheory ProbabilityTheory
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3 Algsuperdiff.Section5.Support
open SpontaneousStochasticity.Localexit SpontaneousStochasticity.CoarseObservables

variable {d : ℕ} {gamma cstar : ℝ} {P : ProbabilityMeasure (ShellSequence d)}

/-- The bad event at level zero combines comparison failure and the J2 derivative test. -/
@[expose] noncomputable def chainLevelZeroBad (hP : ShellLaw d gamma cstar P)
    (nu : {v : ℝ // 0 < v}) (Creg a eps : ℝ) (e : Vec d) (j : ℕ) :
    Set (ShellSequence d) :=
  (localexitLowShellEvent (cutoffABKModel P hP nu) Creg (chainCenter e j) eps)ᶜ ∪
    {w | a * eps * (Real.sqrt gamma)⁻¹ < localexitShellSize (chainCenter e j) (w 0)}

/-- Failure of the derivative budget on one of the enlarged cover cubes. -/
@[expose] noncomputable def chainLargeShellBad (gamma : ℝ) (a eps : ℝ) (e : Vec d)
    (l i : ℕ) : Set (ShellSequence d) :=
  {w | a * eps * (Real.sqrt gamma)⁻¹ * (3 : ℝ) ^ (-(l : ℝ) / 8) <
    chainShellSize (l : ℤ) (chainCoverCenter e ((3 : ℝ) ^ l) i) (w (l : ℤ))}

theorem measurableSet_chainLevelZeroBad_local (hP : ShellLaw d gamma cstar P)
    (nu : {v : ℝ // 0 < v}) (Creg a eps : ℝ) (e : Vec d) (j : ℕ) :
    MeasurableSet[Cutoff.lowerShellLocalSigma 0 (closedCubeAt (chainCenter e j) 0)]
      (chainLevelZeroBad hP nu Creg a eps e j) := by
  let y := chainCenter e j
  have hc : IsOpen (cubeSetAt y 0) := by rw [cubeSetAt_eq_ball]; exact Metric.isOpen_ball
  have hσ := (Shell.lowerSigma_le_lowerShellLocalSigma 0 hc).trans
    (Provider.BadEvents.lowerShellLocalSigma_mono le_rfl (cubeSetAt_subset_closedCubeAt y 0))
  have hm := hσ _ (measurableSet_localexitLowShellEvent (cutoffABKModel P hP nu) Creg y eps)
  have hz : Measurable[Cutoff.lowerShellLocalSigma 0 (closedCubeAt y 0)]
      (fun w : ShellSequence d => localexitShellSize y (w 0)) := by
    have h := (measurable_localexitShellSize_lihLocalSigma y).comp
      (Cutoff.measurable_lowerShellLocal_coordinate 0 (closedCubeAt y 0) 0)
    simpa only [Nat.cast_zero, sub_zero, Function.comp_def] using h
  exact hm.compl.union (measurableSet_lt measurable_const hz)

theorem measurableSet_chainLargeShellBad_local (a eps : ℝ) (e : Vec d) (l i : ℕ) :
    MeasurableSet[Cutoff.lowerShellLocalSigma (l : ℤ)
      (closedCubeAt (chainCoverCenter e ((3 : ℝ) ^ l) i) (l : ℤ))]
      (chainLargeShellBad gamma a eps e l i) := by
  let y := chainCoverCenter e ((3 : ℝ) ^ l) i
  have h := (measurable_chainShellSize_local l y).comp
    (Cutoff.measurable_lowerShellLocal_coordinate l (closedCubeAt y l) 0)
  exact measurableSet_lt measurable_const (by simpa only [Nat.cast_zero, sub_zero, Function.comp_def] using h)

theorem measurableSet_chainLargeShellBad_index {I : Set ℤ} {l : ℕ} (hl : (l : ℤ) ∈ I)
    (a eps : ℝ) (e : Vec d) (i : ℕ) :
    MeasurableSet[Cutoff.shellIndexSigma I]
      (chainLargeShellBad gamma a eps e l i) :=
  measurableSet_lt measurable_const ((measurable_chainShellSize l
    (chainCoverCenter e ((3 : ℝ) ^ l) i)).comp
      (Cutoff.measurable_shellCoordinate_shellIndexSigma hl))

private theorem chain_local_avoidance (l : ℤ) (U : ℕ → Set (Vec d))
    (bad : ℕ → Set (ShellSequence d))
    (hbad : ∀ i, MeasurableSet[Cutoff.lowerShellLocalSigma l (U i)] (bad i))
    (s : Finset ℕ) :
    MeasurableSet[Cutoff.lowerShellLocalSigma l (⋃ j ∈ s, U j)]
      {w | ∀ j ∈ s, w ∉ bad j} := by
  let V := ⋃ j ∈ s, U j
  let m := Cutoff.lowerShellLocalSigma l V
  have hm (j : ℕ) (hj : j ∈ s) : MeasurableSet[m] (bad j) := by
    have hsub : U j ⊆ V := fun _ hx => Set.mem_iUnion₂.mpr ⟨j, hj, hx⟩
    have hσ : Cutoff.lowerShellLocalSigma l (U j) ≤ m :=
      Provider.BadEvents.lowerShellLocalSigma_mono le_rfl hsub
    exact hσ _ (hbad j)
  have heq : {w | ∀ j ∈ s, w ∉ bad j} = ⋂ j ∈ s, (bad j)ᶜ := by
    ext w
    simp only [Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_compl_iff]
  change MeasurableSet[m] _
  rw [heq]
  exact MeasurableSet.iInter fun j => MeasurableSet.iInter fun hj : j ∈ s => (hm j hj).compl

private theorem chain_outside_neighbor_separation (e : Vec d) (he : euclideanNorm e = 1)
    (l : ℤ) (step R : ℝ) (hstep : 0 ≤ step)
    (hR : 2 * Real.sqrt d * (3 : ℝ) ^ l ≤ R * step)
    (i : ℕ) (s : Finset ℕ) (his : i ∉ s) (hdis : Disjoint s (chainNeighbors R i)) :
    ∀ ⦃x y : Vec d⦄, x ∈ closedCubeAt (((i : ℝ) * step) • e) l →
      y ∈ (⋃ j ∈ s, closedCubeAt (((j : ℝ) * step) • e) l) →
      Real.sqrt d * (3 : ℝ) ^ l ≤ vecNorm (x - y) := by
  intro x y hx hy
  obtain ⟨j, hj, hyj⟩ := Set.mem_iUnion₂.mp hy
  have hdist : R ≤ |(j : ℝ) - i| := by
    by_contra! h
    exact Finset.disjoint_left.mp hdis hj
      (mem_chainNeighbors_of_lt (by rintro rfl; exact his hj) h)
  apply chainCube_separated e he l rfl _ hx hyj
  rw [← sub_mul, abs_mul, abs_of_nonneg hstep, abs_sub_comm (i : ℝ)]
  exact hR.trans (mul_le_mul_of_nonneg_right hdist hstep)

private theorem chain_avoidance_indep (M : ABKModel d) (e : Vec d) (he : euclideanNorm e = 1)
    (l : ℤ) (step R : ℝ) (hstep : 0 ≤ step)
    (hR : 2 * Real.sqrt d * (3 : ℝ) ^ l ≤ R * step)
    (bad : ℕ → Set (ShellSequence d))
    (hbad : ∀ i : ℕ, MeasurableSet[Cutoff.lowerShellLocalSigma l
      (closedCubeAt (((i : ℝ) * step) • e) l)] (bad i))
    (i : ℕ) (s : Finset ℕ) (his : i ∉ s) (hdis : Disjoint s (chainNeighbors R i)) :
    IndepSet (bad i) {w | ∀ j ∈ s, w ∉ bad j} M.P.toMeasure := by
  let U (j : ℕ) := closedCubeAt (((j : ℝ) * step) • e) l
  let V := ⋃ j ∈ s, U j
  have hU (j : ℕ) : MeasurableSet (U j) := by
    dsimp only [U]
    rw [closedCubeAt_eq_closedBall]
    exact Metric.isClosed_closedBall.measurableSet
  have hV : MeasurableSet V := MeasurableSet.iUnion fun j =>
    MeasurableSet.iUnion fun _ : j ∈ s => hU j
  have hi : Indep (Cutoff.lowerShellLocalSigma l (U i))
      (Cutoff.lowerShellLocalSigma l V) M.P.toMeasure :=
    Cutoff.indep_lowerShellLocalSigma_of_cutoff_separation M l (hU i) hV
      (chain_outside_neighbor_separation e he l step R hstep hR i s his hdis)
  exact hi.indepSet_of_measurableSet (hbad i) (chain_local_avoidance l U bad hbad s)

/-- At level zero each test is independent of the joint avoidance of all tests
beyond (16√d) indices. -/
theorem chainLevelZeroBad_indep (hP : ShellLaw d gamma cstar P)
    (nu : {v : ℝ // 0 < v}) (Creg a eps : ℝ) (e : Vec d) (he : euclideanNorm e = 1)
    (i : ℕ) (s : Finset ℕ) (his : i ∉ s)
    (hdis : Disjoint s (chainNeighbors (16 * Real.sqrt d) i)) :
    IndepSet (chainLevelZeroBad hP nu Creg a eps e i)
      {w | ∀ j ∈ s, w ∉ chainLevelZeroBad hP nu Creg a eps e j} P.toMeasure := by
  refine chain_avoidance_indep (cutoffABKModel P hP nu) e he 0 (1 / 8)
    (16 * Real.sqrt d) (by norm_num) ?_ _ ?_ i s his hdis
  · rw [zpow_zero]
    ring_nf
    exact le_rfl
  · intro j
    have heq : ((j : ℝ) * (1 / 8)) • e = chainCenter e j := by rw [chainCenter]; congr 1; ring
    rw [heq]
    exact measurableSet_chainLevelZeroBad_local hP nu Creg a eps e j

/-- At each positive level the enlarged cubes have the corresponding
joint avoidance independence beyond (4√d) indices. -/
theorem chainLargeShellBad_indep (hP : ShellLaw d gamma cstar P)
    (nu : {v : ℝ // 0 < v}) (a eps : ℝ) (e : Vec d) (he : euclideanNorm e = 1)
    (l i : ℕ) (s : Finset ℕ) (his : i ∉ s)
    (hdis : Disjoint s (chainNeighbors (4 * Real.sqrt d) i)) :
    IndepSet (chainLargeShellBad gamma a eps e l i)
      {w | ∀ j ∈ s, w ∉ chainLargeShellBad gamma a eps e l j} P.toMeasure := by
  refine chain_avoidance_indep (cutoffABKModel P hP nu) e he (l : ℤ) ((3 : ℝ) ^ l / 2)
    (4 * Real.sqrt d) (by positivity) ?_ _ ?_ i s his hdis
  · rw [zpow_natCast]
    ring_nf
    exact le_rfl
  · intro j
    have heq : ((j : ℝ) * ((3 : ℝ) ^ l / 2)) • e = chainCoverCenter e ((3 : ℝ) ^ l) j := by
      rw [chainCoverCenter, mul_div_assoc]
    rw [heq]
    exact measurableSet_chainLargeShellBad_local a eps e l j (gamma := gamma)

/-- The level-zero union bound with the (J2) derivative tail. -/
theorem chainLevelZeroBad_bound (hP : ShellLaw d gamma cstar P)
    (nu : {v : ℝ // 0 < v}) (Creg a eps : ℝ) (e : Vec d) (j : ℕ)
    (hg : 0 < gamma) (ht : 1 ≤ a * eps * (Real.sqrt gamma)⁻¹) :
    P.toMeasure.real (chainLevelZeroBad hP nu Creg a eps e j) ≤
      P.toMeasure.real
        (localexitLowShellEvent (cutoffABKModel P hP nu) Creg (chainCenter e j) eps)ᶜ +
      Real.exp (-(a ^ 2 * eps ^ 2 * gamma⁻¹)) := by
  have h := chainShellSize_tail hP nu 0 le_rfl (chainCenter e j) _ ht
  have h₀ : (3 : ℝ) ^ ((gamma - 1) * ((0 : ℤ) : ℝ)) = 1 := by
    rw [Int.cast_zero, mul_zero, Real.rpow_zero]
  have hsq : (a * eps * (Real.sqrt gamma)⁻¹) ^ 2 = a ^ 2 * eps ^ 2 * gamma⁻¹ := by
    rw [mul_pow, mul_pow, inv_pow, Real.sq_sqrt hg.le]
  rw [h₀, one_mul, hsq] at h
  simp only [chainShellSize_zero] at h
  exact (measureReal_union_le _ _).trans (add_le_add_right h _)

/-- The positive-level bad event has the stated stretched shell tail. -/
theorem chainLargeShellBad_bound (hP : ShellLaw d gamma cstar P)
    (nu : {v : ℝ // 0 < v}) (a eps : ℝ) (e : Vec d) {l : ℕ} (hl : 1 ≤ l) (i : ℕ)
    (hg : 0 < gamma ∧ gamma ≤ 1 / 32) (ht : 1 ≤ a * eps * (Real.sqrt gamma)⁻¹) :
    P.toMeasure.real (chainLargeShellBad gamma a eps e l i) ≤ chainLargeShellFailure gamma a eps l :=
  chainShellSize_large_tail hP nu hl _ a eps hg ht

end SpontaneousStochasticity.Chain
