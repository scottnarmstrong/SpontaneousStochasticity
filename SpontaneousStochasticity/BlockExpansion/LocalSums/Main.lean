module

public import SpontaneousStochasticity.BlockExpansion.Interfaces.Moments
import SpontaneousStochasticity.BlockExpansion.LocalSums.Coloring
import SpontaneousStochasticity.LocalBlock.CellColors
import Mathlib.Tactic.Choose

/-! # Sums of local random variables

On the grid of spacing three to the power m − 1, equal coordinate residues
force the observation windows far enough apart for lower-shell independence.
-/

public section

namespace SpontaneousStochasticity.BlockExpansion

open MeasureTheory ProbabilityTheory Homogenization
open scoped ENNReal

namespace LocalSums

variable {d : ℕ}

private def residue {q : ℕ} (hq : 0 < q) (a : ℤ) : Fin q :=
  ⟨(a % q).toNat, by
    have h := Int.emod_lt_of_pos a (show 0 < (q : ℤ) by exact_mod_cast hq)
    omega⟩

private lemma residue_eq {q : ℕ} (hq : 0 < q) {a b : ℤ}
    (h : residue hq a = residue hq b) : a % (q : ℤ) = b % (q : ℤ) := by
  have hn : (q : ℤ) ≠ 0 := by positivity
  have ha := Int.emod_nonneg a hn
  have hb := Int.emod_nonneg b hn
  have he : (a % q).toNat = (b % q).toNat := congrArg Fin.val h
  omega

private lemma window_gap (m : ℤ) {j : ℕ} (hj : 9 + Real.sqrt d ≤ (3 : ℝ) ^ j) :
    Real.sqrt d * (3 : ℝ) ^ m ≤ (3 : ℝ) ^ (m - 1) * ((↑(3 ^ (j + 1) : ℕ) : ℤ) : ℝ)
      - (3 : ℝ) ^ (m + 2) := by
  calc
    _ ≤ ((3 : ℝ) ^ j - 9) * (3 : ℝ) ^ m :=
      mul_le_mul_of_nonneg_right (by linarith only [hj]) (by positivity)
    _ = _ := by
      rw [zpow_sub₀ (by norm_num : (3 : ℝ) ≠ 0), zpow_add₀ (by norm_num : (3 : ℝ) ≠ 0)]
      push_cast
      rw [pow_succ]
      norm_num
      ring

private lemma class_independent {γ cstar : ℝ} {P : ProbabilityMeasure (ShellSequence d)}
    (hP : ShellLaw d γ cstar P) (m : ℤ) {j : ℕ} (hj : 9 + Real.sqrt d ≤ (3 : ℝ) ^ j)
    (T : Finset (Vec d)) (l : Vec d → Fin d → ℤ)
    (hl : ∀ y ∈ T, y = ((3 : ℝ) ^ (m - 1)) • (fun i => (l y i : ℝ)))
    (hr : ∀ a ∈ T, ∀ b ∈ T, ∀ i, l a i % (↑(3 ^ (j + 1) : ℕ) : ℤ) =
      l b i % (↑(3 ^ (j + 1) : ℕ) : ℤ))
    (Y : Vec d → ShellSequence d → ℝ)
    (hY : ∀ y ∈ T, @Measurable _ _ (Shell.lowerSigma m (cube y (m + 2))) _ (Y y)) :
    iIndepFun (fun y : T => Y y.val) P.toMeasure := by
  have hw : iIndep (fun y : T => Shell.lowerSigma m (cube y.val (m + 2))) P.toMeasure := by
    apply Shell.iIndep_lowerSigma_of_separated hP m (fun y : T => cube y.val (m + 2))
    · intro y
      rw [cube, Classical.openCube_eq_supBall _ (by positivity)]
      exact measurableSet_ball
    intro a b hab x y hx hy
    have hne : l a.val ≠ l b.val := by
      intro he
      apply hab
      apply Subtype.ext
      exact (hl a.val a.property).trans (by rw [he]; exact (hl b.val b.property).symm)
    rw [hl a.val a.property] at hx
    rw [hl b.val b.property] at hy
    exact (window_gap m hj).trans (LocalBlock.localBlock_color_window_separation _
      (by positivity) hne (hr a.val a.property b.val b.property)
      (zpow_pos (by norm_num : (0 : ℝ) < 3) (m - 1)) hx hy)
  rw [iIndepFun_iff_iIndep (fun _ => inferInstance)]
  exact iIndep_of_iIndep_of_le hw fun y => (hY y.val y.property).comap_le

end LocalSums

open LocalSums

/-- Lemma 5.2. The second and fourth norms of the centered sum grow at most
as the square root of the number of grid points, uniformly in the cutoff. -/
theorem localSums : localSumsStmt := by
  classical
  intro d _hd
  have hex : ∃ j : ℕ, 9 + Real.sqrt d ≤ (3 : ℝ) ^ j := by
    obtain ⟨j, hj⟩ := pow_unbounded_of_one_lt (9 + Real.sqrt d) (by norm_num : (1 : ℝ) < 3)
    exact ⟨j, hj.le⟩
  let j := Nat.find hex
  have hj : 9 + Real.sqrt d ≤ (3 : ℝ) ^ j := Nat.find_spec hex
  let q := 3 ^ (j + 1)
  have hq : 0 < q := by dsimp [q]; positivity
  let K := Fin d → Fin q
  have hcard : Fintype.card K = q ^ d := by simp [K]
  refine ⟨3 * Real.sqrt (Fintype.card K), by rw [hcard]; positivity, ?_⟩
  intro γ cstar P hP m S hS p hp Y hY
  unfold OnGrid at hS
  choose! l hl using hS
  let color (y : Vec d) : K := fun i => residue hq (l y i)
  apply colored_sum_le S color hp Y (fun y hy => (hY y hy).1)
  intro c
  apply class_independent hP m hj _ l (fun y hy => hl y (Finset.mem_filter.mp hy).1)
  · intro a ha b hb i
    have h : color a = color b :=
      (Finset.mem_filter.mp ha).2.trans (Finset.mem_filter.mp hb).2.symm
    exact residue_eq hq (congrFun h i)
  · intro y hy
    exact (hY y (Finset.mem_filter.mp hy).1).2

end SpontaneousStochasticity.BlockExpansion
