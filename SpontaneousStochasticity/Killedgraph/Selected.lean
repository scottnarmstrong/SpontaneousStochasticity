module

public import SpontaneousStochasticity.Interfaces.Invariance
public import SpontaneousStochasticity.Interfaces.Event
import SpontaneousStochasticity.Twoform.Adjoint
import Mathlib.MeasureTheory.Measure.Portmanteau

/-! # Initial positions and invariance for the selected signed path laws -/

public section

namespace SpontaneousStochasticity.Killedgraph

open Algsuperdiff.Frozen.Assumptions Filter Homogenization MarkovProcess MeasureTheory Set
open Interfaces.Event Interfaces.Invariance Interfaces.Lpselect
open scoped Matrix.Norms.Elementwise NNReal Topology

/-- Weak limits preserve the closed condition that the path starts at the specified point. -/
theorem killedgraph_selected_initial {d : ℕ} (hd : 2 ≤ d) {gamma : ℝ}
    (hg : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32)
    {j : OmegaReg d gamma} {L : Vec d → PathLaw d}
    (hL : isSelectedPathLaw hd hg j L) (x : Vec d) :
    ∀ᵐ w ∂(L x).toMeasure, (w : ContinuousPath (Vec d)) 0 = x := by
  let l : Filter {v : ℝ // 0 < v} := comap Subtype.val (𝓝[>] (0 : ℝ))
  let : l.NeBot := Twoform.twoform_viscosity_neBot
  let B := {w : ContinuousPath (Vec d) | w 0 = x}
  have hB : IsClosed B := isClosed_eq (ContinuousPath.continuous_eval 0) continuous_const
  have hMass (nu : {v : ℝ // 0 < v}) :
      (Viscous.livePathLawFor hd hg j nu x).toMeasure B = 1 := by
    obtain ⟨_, hK⟩ := (Viscous.livePathLawFor_isViscousPathFamily hd hg j nu).1
    exact hK.2.2.1 x
  have hlim := ProbabilityMeasure.limsup_measure_closed_le_of_tendsto (hL x) hB
  change (limsup (fun nu : {v : ℝ // 0 < v} =>
    (Viscous.livePathLawFor hd hg j nu x).toMeasure B) l) ≤ (L x).toMeasure B at hlim
  rw [funext hMass, Filter.limsup_const (f := l)] at hlim
  exact (mem_ae_iff_prob_eq_one hB.measurableSet).mpr (le_antisymm prob_le_one hlim)

private theorem killedgraph_negate_negate {d : ℕ} (j : ShellSequence d) :
    ShellField.negateSequence (ShellField.negateSequence j) = j := by
  funext n
  apply ShellField.ext
  intro x
  simp only [ShellField.negateSequence_apply, ShellField.negate_apply, neg_neg]

private theorem killedgraph_full_family_at_sample
    {d : ℕ} (hd : 2 ≤ d) {gamma : ℝ} (hg : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32)
    {A : Set (ShellSequence d)} (hA : A ⊆ OmegaReg d gamma)
    (L : A → Vec d → PathLaw d) (hsign : SignInvariant A)
    (hcompact : ∀ j : A, Interfaces.Markov.selectedCompactUniform hd hg ⟨j.1, hA j.2⟩ (L j))
    (j : A) :
    ∃ (P : ProbabilityMeasure (ShellSequence d)) (B : Set (ShellSequence d))
      (hB : B ⊆ OmegaReg d gamma) (LB : B → Vec d → PathLaw d) (k : B),
      IsInviscidLimitFamily P (Viscous.livePathLawFor hd hg) B hB LB ∧ LB k = L j := by
  let B : Set (ShellSequence d) := {j.1, ShellField.negateSequence j.1}
  have hjB : j.1 ∈ B := mem_insert _ _
  have hBA : B ⊆ A := by
    intro k hk
    rcases (show k = j.1 ∨ k = ShellField.negateSequence j.1 from hk) with rfl | rfl
    · exact j.2
    · exact (hsign j.1).2 j.2
  let : T1Space (ShellField d) := by
    change @T1Space (ShellField d) (shellFieldCompactOpenTopology d)
    unfold shellFieldCompactOpenTopology ShellField
    infer_instance
  let : MeasurableSingletonClass (ShellField d) :=
    ⟨fun _ => isClosed_singleton.measurableSet⟩
  have hB : MeasurableSet B := (measurableSet_singleton _).insert _
  let P : ProbabilityMeasure (ShellSequence d) := ⟨Measure.dirac j.1, inferInstance⟩
  let Breg := hBA.trans hA
  let LB (k : B) : Vec d → PathLaw d := L ⟨k.1, hBA k.2⟩
  have hinv : SignInvariant B := by
    intro k
    change (ShellField.negateSequence k = j.1 ∨
      ShellField.negateSequence k = ShellField.negateSequence j.1) ↔
      (k = j.1 ∨ k = ShellField.negateSequence j.1)
    constructor
    · rintro (h | h)
      · exact Or.inr ((killedgraph_negate_negate k).symm.trans (congrArg _ h))
      · exact Or.inl ((killedgraph_negate_negate k).symm.trans
          ((congrArg ShellField.negateSequence h).trans (killedgraph_negate_negate j.1)))
    · rintro (rfl | rfl)
      · exact Or.inr rfl
      · exact Or.inl (killedgraph_negate_negate j.1)
  have hfamily : IsInviscidLimitFamily P (Viscous.livePathLawFor hd hg) B Breg LB := by
    refine ⟨hinv, hB, ?_, ?_⟩
    · exact Measure.dirac_apply_of_mem hjB
    · intro k
      exact hcompact ⟨k.1, hBA k.2⟩
  exact ⟨P, B, Breg, LB, ⟨j.1, hjB⟩, hfamily, rfl⟩

/-- At each selected sample one can apply the full-event invariance theorem on
the two signs of that sample, equipped with its Dirac probability measure.
Conditional on the invariance statement. -/
theorem killedgraph_selected_invariance_cond (h_invariance : dissInvarianceStmt)
    {d : ℕ} (hd : 2 ≤ d) {gamma : ℝ} (hg : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32)
    {A : Set (ShellSequence d)} (hA : A ⊆ OmegaReg d gamma)
    (L : A → Vec d → PathLaw d) (hsign : SignInvariant A)
    (hcompact : ∀ j : A, Interfaces.Markov.selectedCompactUniform hd hg ⟨j.1, hA j.2⟩ (L j))
    (j : A) : hasDissipationLebesgueInvariance (L j) := by
  obtain ⟨P, B, hB, LB, k, hfamily, hEq⟩ := killedgraph_full_family_at_sample hd hg hA L hsign hcompact j
  rw [← hEq]
  exact (h_invariance d hd gamma hg).2 P B hB LB hfamily k

/-- The selected whole-space path kernel extends to a strongly continuous contraction
semigroup. -/
theorem killedgraph_selected_wholeSpace_cond (h_invariance_ii : dissInvarianceIiStmt)
    {d : ℕ} (hd : 2 ≤ d) {gamma : ℝ} (hg : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32)
    {A : Set (ShellSequence d)} (hA : A ⊆ OmegaReg d gamma)
    (L : A → Vec d → PathLaw d) (hsign : SignInvariant A)
    (hcompact : ∀ j : A, Interfaces.Markov.selectedCompactUniform hd hg ⟨j.1, hA j.2⟩ (L j))
    (j : A) : ∃! S, isWholeSpacePathSemigroup (L j) S := by
  obtain ⟨P, B, hB, LB, k, hfamily, hEq⟩ := killedgraph_full_family_at_sample hd hg hA L hsign hcompact j
  rw [← hEq]
  exact (h_invariance_ii.2 d hd gamma hg).2 P B hB LB hfamily k

end SpontaneousStochasticity.Killedgraph
