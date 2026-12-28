module

public import SpontaneousStochasticity.CoarseObservables.Model
public import Algsuperdiff.Frozen.Section3.InductionState
import Algsuperdiff.Frozen.Section3.BaseCase
import Algsuperdiff.Frozen.Section3.InductionStep
import Algsuperdiff.Frozen.Section3.InductionBounds
import Algsuperdiff.Frozen.Section3.CoarseEllipticityBounds
import Algsuperdiff.Section3.Provider.Induction.StateCalculus

/-! # The common fixed-cutoff induction state

Choose the induction parameter before the disorder, shell law, cutoff,
and viscosity. The same parameter meets the ellipticity threshold.
-/

public section

namespace SpontaneousStochasticity.Composite

open Algsuperdiff.Section3 MeasureTheory
open SpontaneousStochasticity.CoarseObservables

/-- The state at every cutoff, with the budget gates for the defect and
ellipticity estimates at the indices used in the fixed-cutoff argument. -/
theorem cutoff_induction_state (d : ℕ) (cstar : ℝ) :
    ∃ (E : {e : ℝ // 1 ≤ e}) (Ccg γ₀ : ℝ), 0 < Ccg ∧ 0 < γ₀ ∧
      max (Real.exp (Ccg / (1 / 16))) cstar⁻¹ ≤ (E : ℝ) ∧
      γ₀ ≤ ((E : ℝ)⁻¹) ^ 10 ∧ 8 * γ₀ ≤ 1 / 512 ∧
      ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
        ∀ (P : ProbabilityMeasure (ShellSequence d)) (hP : ShellLaw d γ cstar P)
          (m : ℤ) (ν : {v : ℝ // 0 < v}),
          Algsuperdiff.Frozen.Section3.inductionState (cutoffABKModel P hP ν) (m - 1) E := by
  obtain ⟨_, Cstart, _, _, hbase⟩ := Algsuperdiff.Frozen.Section3.base_case d
  obtain ⟨Cstep, _, hstep⟩ := Algsuperdiff.Frozen.Section3.induction_step d
  obtain ⟨Cdef, _, _⟩ := Algsuperdiff.Frozen.Section3.induction_bounds d
  obtain ⟨Ccg, hCcg, _⟩ := Algsuperdiff.Frozen.Section3.coarse_ellipticity_bounds d
  let Ebase := Cstart * (Real.sqrt cstar)⁻¹
  let Edef := max (Cstep * cstar⁻¹) (Cdef * cstar⁻¹)
  let Ecg := max (Real.exp (Ccg / (1 / 16))) cstar⁻¹
  let E : {e : ℝ // 1 ≤ e} := ⟨max 1 (max Ebase (max Edef Ecg)), le_max_left _ _⟩
  have hEbase : Ebase ≤ (E : ℝ) := (le_max_left _ _).trans (le_max_right _ _)
  have hEstep : Cstep * cstar⁻¹ ≤ (E : ℝ) :=
    (le_max_left _ _).trans ((le_max_left _ _).trans
      ((le_max_right _ _).trans (le_max_right _ _)))
  have hEcg : Ecg ≤ (E : ℝ) :=
    (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hEpos : 0 < (E : ℝ) := zero_lt_one.trans_le E.2
  let g := min (((E : ℝ)⁻¹) ^ 10) (1 / 4096)
  refine ⟨E, Ccg, g, hCcg, lt_min (pow_pos (inv_pos.mpr hEpos) _) (by norm_num),
    hEcg, min_le_left _ _, ?_, ?_⟩
  · have hg : g ≤ 1 / 4096 := min_le_right _ _
    calc
      8 * g ≤ 8 * (1 / 4096 : ℝ) := mul_le_mul_of_nonneg_left hg (by norm_num)
      _ = 1 / 512 := by norm_num
  · intro γ _ hγle P hP m ν
    let M := cutoffABKModel P hP ν
    have hc : Disorder.cstar M = cstar := cutoffABKModel_cstar P hP ν
    obtain ⟨Estart, heq, hstart⟩ := (hbase M).2.2.2
    rw [hc] at heq
    have hbridge : (Estart : ℝ) ≤ (E : ℝ) := heq ▸ hEbase
    have hstepGate : Cstep * (Disorder.cstar M)⁻¹ ≤ (E : ℝ) := by
      rwa [hc]
    have hreg : M.gamma ≤ ((E : ℝ)⁻¹) ^ 10 := hγle.trans (min_le_left _ _)
    exact Algsuperdiff.Section3.Provider.Induction.inductionState_of_base_of_step_of_E_le
      hstart hbridge (fun n hn => hstep M n E hstepGate hreg hn) (m - 1)

end SpontaneousStochasticity.Composite
