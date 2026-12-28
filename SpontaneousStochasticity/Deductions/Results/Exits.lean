module

public import SpontaneousStochasticity.Deductions.Results.Operators
public import SpontaneousStochasticity.Deductions.Exits.Main
public import SpontaneousStochasticity.Deductions.Tightness.Main
public import SpontaneousStochasticity.Deductions.Selection.Main
public import SpontaneousStochasticity.Deductions.Occupation.Main
public import SpontaneousStochasticity.Deductions.Occupation.Limits
public import SpontaneousStochasticity.Deductions.Occupation.Lattice
public import SpontaneousStochasticity.Deductions.Polarity.Main
public import SpontaneousStochasticity.Deductions.Paths.Main
public import SpontaneousStochasticity.Deductions.Event.Main
public import SpontaneousStochasticity.Deductions.Thresholds.Common
public import SpontaneousStochasticity.PathResults.GreenOperator.Main
public import SpontaneousStochasticity.PathResults.GreenCube.Main
public import SpontaneousStochasticity.PathResults.ExitGrid.Main
public import SpontaneousStochasticity.PathResults.ExitGrid.Events
public import Algsuperdiff.Assumptions.ShellField.SequenceLaw
public import SpontaneousStochasticity.Goodexit.SignedDepth
public import SpontaneousStochasticity.Deductions.Invariant.Main
public import SpontaneousStochasticity.Event.Threshold
public import SpontaneousStochasticity.Threshold.Admissibility
public import SpontaneousStochasticity.Model.OmegaReg.Measurable
public import SpontaneousStochasticity.Model.OmegaReg.BorelCantelli

/-! # Exits, tightness, and selection -/

public section

namespace SpontaneousStochasticity.Deductions.Results

open PathResults Interfaces.Tight Interfaces.Event Interfaces.Occupation
open Homogenization MeasureTheory Set Filter MarkovProcess
open Algsuperdiff.Frozen.Assumptions
open scoped ENNReal NNReal

/-- Lemma 7.12: the small-viscosity exit estimate. -/
theorem tightnessI : tightnessIStmt := Exits.tightnessI cubeExits viscousLaws lattice iterates

section

open PathResults.ExitGrid
open Algsuperdiff.StochasticProcess.Common.Regularity.Campanato (triadicLattice)
open Filter Homogenization MarkovProcess MeasureTheory Set Viscous
open Interfaces.Gridselect Interfaces.Tight
open scoped ENNReal NNReal Topology

variable {d : ℕ} {γ c : ℝ} {hd : 2 ≤ d} {hg : 0 < γ ∧ γ ≤ 1 / 32}
  {P : ProbabilityMeasure (ShellSequence d)} {A : ExitEvents d} {k : ℕ → ℕ}

private theorem selection_of_exits [NeZero d] {B : Set (ShellSequence d)}
    (hB : Interfaces.Closed.isClosedCubeEvent hd hg P B)
    {a : ℝ} (hc : c ∈ Ioc (0 : ℝ) 1) (hca : c ≤ a)
    (hk : ∀ N : ℕ, 1 ≤ N → isLimitGridGap d c N (k N))
    (hex : ∀ m n : ℤ, (d : ℤ) + 3 ≤ m - n →
      ∀ z ∈ triadicLattice (d := d) ((3 : ℝ) ^ (m - 2)),
        ∃ E, isSmallViscosityExitEvent hd hg P a m n z E) :
    ∃ A, selectionGrid hd hg P c k B A := by
  choose! E hE using hex
  let A : ExitEvents d := fun m n z => E m n z ∩ B
  have hA : ∀ m n : ℤ, (d : ℤ) + 3 ≤ m - n →
      ∀ z ∈ triadicLattice (d := d) ((3 : ℝ) ^ (m - 2)),
        isSmallViscosityExitEvent hd hg P c m n z (A m n z) :=
    fun m n h z hz => restrict_exit_event hB.1 hB.2.1 hca (hE m n h z hz)
  obtain ⟨hm, hp, C, hC⟩ := grid_probability hB.1 hB.2.1 hc hk hA
  exact ⟨A, hB, fun m n h z hz => ⟨inter_subset_right, hA m n h z hz⟩,
    hm, hp, bounds_on_grid hc.1 hk hC hA⟩

/-- Lemmas 7.12 and 7.13: one full event gives the explicit path modulus bound on compact sets and
vanishing arrival probability from infinity for both signs. The rate and least scale gaps are chosen
before the shell law. -/
theorem exitGrid : exitGridStmt := by
  intro d hd cstar hcstar
  let : NeZero d := ⟨by omega⟩
  obtain ⟨g₁, hg₁, hcap, hclosed⟩ := closedEvent d cstar hd hcstar
  obtain ⟨g₂, hexit⟩ := tightnessI d hd cstar hcstar
  refine ⟨⟨min g₁ g₂.1, lt_min hg₁ g₂.2.1, (min_le_left _ _).trans hcap⟩, ?_⟩
  intro γ hγ
  obtain ⟨h₁, h₂⟩ := le_min_iff.mp hγ.2
  obtain ⟨a, ha, he⟩ := hexit γ ⟨hγ.1, h₂⟩
  have hc : min a 1 ∈ Ioc (0 : ℝ) 1 := ⟨lt_min ha zero_lt_one, min_le_right _ _⟩
  obtain ⟨k, hk⟩ := exists_gaps d hc.1
  refine ⟨min a 1, k, hc, hk, ?_⟩
  intro P hP
  obtain ⟨B, hB⟩ := hclosed γ hγ.1 h₁ P hP
  exact ⟨B, selection_of_exits hB hc (min_le_left _ _) hk (he P hP)⟩

end

/-- Proposition 2.6: tightness on the grid. -/
theorem gridTight : gridTightStmt := Tightness.gridTight viscousLaws

/-- Proposition 2.6: inviscid tightness. -/
theorem tightnessIi : tightnessIiStmt := Tightness.tightnessIi viscousLaws exitGrid

/-- Proposition 2.6: tightness on the supplied full event. -/
theorem tightnessOnOmegaTight : tightnessOnOmegaTightStmt := Tightness.tightnessOnOmegaTight viscousLaws

/-- Proposition 2.7: compact-uniform limits at a selected sample. -/
theorem sampleSelectionUniform : Selection.sampleSelectionUniformStmt :=
  Selection.sampleSelectionUniform viscousLaws selectionOfLaws occupationMartingale stoppedUniqueness

/-- Proposition 2.7: selection at a single regular sample. -/
theorem sampleSelection : sampleSelectionStmt :=
  Selection.sampleSelection_of_uniform sampleSelectionUniform

/-- Proposition 2.8: stopped tests for the selected families. -/
theorem stoppedTests : Interfaces.Stopped.stoppedTestsStmt :=
  Selection.stoppedTests viscousLaws selectionOfLaws occupationMartingale stoppedUniqueness

/-- Proposition 2.9(i): killed occupation identification. -/
theorem occupationModulusI : occupationModulusIStmt :=
  Occupation.occupationModulusI viscousLaws occupationMartingale

/-- Proposition 2.9(ii): null occupation at every selected sample with lattice limits. -/
theorem nullAtLimit : nullAtLimitStmt :=
  Occupation.nullAtLimit viscousLaws occupationMartingale UniformRates.cubeRegularity

/-- Lemma 7.6: duality and invariance of Lebesgue measure. -/
theorem duality : dualityStmt := Invariant.duality

/-- Proposition 2.9(iv): points are polar on a full event. -/
theorem polarEvent : polarEventStmt :=
  Polarity.polarEvent exitGrid lattice iterates sampleSelection gridTight occupationModulusI nullAtLimit duality

/-- Lemma 7.13: grid estimates from the exit events. -/
theorem gridBounds : Polarity.gridBoundsStmt := @PathResults.ExitGrid.bounds_on_grid

/-- Proposition 2.9(iii): the logarithmic modulus on the grid. -/
theorem logarithmic_of_grid : type_of% (@Polarity.logarithmic_of_grid) :=
  @Polarity.logarithmic_of_grid

/-- The selected paths are locally Hölder and have zero quadratic variation. -/
theorem paths : pathsStmt := Paths.paths @logarithmic_of_grid

/-- Proposition 2.7: joint selection on the common event. -/
theorem selectionProp : selectionPropStmt :=
  Event.selectionProp viscousLaws exitGrid gridTight occupationModulusI duality sampleSelectionUniform

/-- Proposition 8.1: the common event for exits and selection. -/
theorem commonEvent : commonEventStmt :=
  Event.commonEvent cubeExits exitGrid gridTight polarEvent sampleSelectionUniform

/-- Proposition 8.1: full invariant restriction for arbitrary supplied thresholds. -/
theorem limitEvent : limitEventStmt :=
  SpontaneousStochasticity.Event.limitEventStmt_cond

/-- Lemma 9.2: the Green operator in a cube. -/
theorem greenOperator : greenOperatorStmt := GreenOperator.greenOperator

/-- Lemma 9.2: comparison of Green operators. -/
theorem greenInCubes : greenCubeStmt := GreenCube.greenCube greenOperator

/-- Lemma 7.11: the tail of the threshold for the exits, with the exit estimates and the estimates
in diffusive cubes for the same threshold. -/
theorem commonThresholds : type_of% (Thresholds.common cubeExits greenInCubes viscousLaws) :=
  Thresholds.common cubeExits greenInCubes viscousLaws

/-- Proposition 7.10 and Lemma 7.11: centered thresholds are the translated thresholds at the
origin. -/
theorem centeredExit : centeredExitEventExistsStmt := by
  intro d hd cstar hc
  obtain ⟨g, p, c, C, A, H, hc', hC, _, _, h⟩ :=
    commonThresholds d hd cstar hc
  refine ⟨c, C, p.delta.1, p.reg, p.injection, p.tolerance, ⟨g.1, g.2⟩, hc', hC, p.delta.2, ?_⟩
  intro γ hγ P hP m l S
  let hg : 0 < γ ∧ γ ≤ 1 / 32 := ⟨hγ.1, hγ.2.trans g.2.2⟩
  let ν := Cellprob.cellDyadicViscosity l.val
  have he : threshold hP p ν m 0 = S := by
    funext j
    have hz : ShellField.translateSequence 0 j = j := funext fun _ => ShellField.translate_zero _
    unfold threshold exitDepth Goodexit.translatedExitDepth
    rw [hz]
    rfl
  obtain ⟨_, hv, _⟩ := h γ hγ P hP
  obtain ⟨hm, _, _, _, htail, _, hp⟩ := hv ν m 0
  refine ⟨he ▸ hm, he ▸ htail, OmegaReg d γ, ?_⟩
  refine ⟨Model.omegaReg_measurableSet γ, Model.omegaReg_measure_eq_one P hP, Subset.rfl, ?_⟩
  intro j neg sample signed t ht b hb
  have hbound : threshold hP p ν m 0 sample.1 ≤ ENNReal.ofReal b := by
    rw [he]
    exact hb
  exact hp sample (hbound.trans_lt ENNReal.ofReal_lt_top) neg _
    (((viscousLaws.2 d hd γ hg ν).2 signed).1) t ht hbound

/-- Theorem 1.1: selection on the common polar event. -/
theorem selectedFamily : Interfaces.Selectroot.selectionStmt :=
  Deductions.selectedFamily viscousLaws centeredExit selectionProp polarEvent

end SpontaneousStochasticity.Deductions.Results
