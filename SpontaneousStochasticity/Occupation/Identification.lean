module

public import SpontaneousStochasticity.Interfaces.Occupation
import SpontaneousStochasticity.Killedlimit.Identification
import SpontaneousStochasticity.SelectionGrid.CubeLimits

/-! # The killed occupation identity for ambient continuous tests -/

public section

namespace SpontaneousStochasticity.Occupation

open Algsuperdiff.StochasticProcess.Common.Regularity.Campanato (triadicLattice)
open Filter Homogenization MeasureTheory Set Topology
open Interfaces.Occupation
open scoped ZeroAtInfty

private noncomputable def occupationRestrictC0 {d : ℕ} {Q : Set (Vec d)}
    (hQ : IsCompact (closure Q)) (f : C(Vec d, ℝ)) (hf : ∀ y ∉ Q, f y = 0) : C₀(Q, ℝ) :=
  ⟨f.restrict Q, by
    refine Metric.tendsto_nhds.mpr fun ε hε => ?_
    let K := {y : Vec d | ε ≤ dist (f y) 0}
    have hKclosed : IsClosed K := isClosed_le continuous_const (f.continuous.dist continuous_const)
    have hKQ : K ⊆ Q := by
      intro y hy
      by_contra hyQ
      exact hε.not_ge (by simpa only [K, mem_ofPred_eq, hf y hyQ, dist_self] using hy)
    have hK : IsCompact K := hQ.of_isClosed_subset hKclosed (hKQ.trans subset_closure)
    have hK' : IsCompact (Subtype.val ⁻¹' K : Set Q) :=
      (Topology.IsEmbedding.subtypeVal.isInducing.isCompact_preimage_iff
        (by simpa only [Subtype.range_coe] using hKQ)).mpr hK
    refine Filter.mem_of_superset hK'.compl_mem_cocompact fun y hy => ?_
    change ¬ ε ≤ dist (f y.1) 0 at hy
    exact lt_of_not_ge hy⟩

private theorem occupation_restrictC0_toBCF {d : ℕ} (z : Vec d) (r : ℝ)
    (f : C(Vec d, ℝ)) (hf : ∀ y ∉ openCube z r, f y = 0) :
    (occupationRestrictC0 (Viscous.viscousCube_domain z r).isBoundedDomain.isBounded.isCompact_closure
      f hf).toBCF = Viscous.restrictCubeContinuous z r f := by
  ext x
  rfl

/-- Killed identification for all starts on an event carrying the selected laws.
The fixed-start identity of the killed limit part applies to any convergent
zero-boundary representative. -/
theorem killedIdentificationStmt_cond : killedIdentificationStmt := by
  intro d hd' hd gamma hg A hA L hL j x M hx lam hlam f hf u hu
  let r : ℝ := (3 : ℝ) ^ M.val
  let Q := openCube (0 : Vec d) r
  let g := occupationRestrictC0 (Viscous.viscousCube_domain (0 : Vec d) r).isBoundedDomain.isBounded.isCompact_closure f hf
  have hg' : g.toBCF = Viscous.restrictCubeContinuous 0 r f :=
    occupation_restrictC0_toBCF 0 r f hf
  have hu' : Interfaces.Gridselect.isZeroKilledResolvent hd hg ⟨j.1, hA j.2⟩ 0
      (pow_pos zero_lt_three M.val) ⟨lam, hlam⟩ g.toBCF u := by
    rw [hg']
    exact hu
  have heq : Viscous.extendCubeDatum Q g.toBCF = f := by
    funext y
    rw [Viscous.extendCubeDatum_apply]
    by_cases hy : y ∈ Q
    · rw [dite_eq_left hy, hg']
      rfl
    · rw [dite_eq_right hy, hf y hy]
  have hid := Killedlimit.killedlimit_occupation_of_selected hd hg ⟨j.1, hA j.2⟩
    (L j) (hL j) (pow_pos zero_lt_three M.val) ⟨lam, hlam⟩ g u hu'
  change u x = ∫ w, Viscous.occupationIntegral Q lam f w ∂(L j x).toMeasure
  simpa only [Viscous.cubeOccupation, heq] using hid.2.2 x hx

private theorem occupation_existsUnique_zeroKilled {d : ℕ} [NeZero d] (hd : 2 ≤ d) {gamma : ℝ}
    (hg : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32) {P : ProbabilityMeasure (ShellSequence d)}
    {Acc : Set (ShellSequence d)} (hcc : Interfaces.Closed.isClosedCubeEvent hd hg P Acc)
    (j : OmegaReg d gamma) (hj : j.1 ∈ Acc) (M : ℕ+) (lam : Ioi (0 : ℝ)) (f : C(Vec d, ℝ)) :
    ∃! u, Interfaces.Gridselect.isZeroKilledResolvent hd hg j 0
      (pow_pos zero_lt_three M.val) lam
      (Viscous.restrictCubeContinuous 0 ((3 : ℝ) ^ M.val) f) u := by
  let m : ℤ := M.val
  have hz : (0 : Vec d) ∈ triadicLattice (d := d) ((3 : ℝ) ^ (m - 2)) := by
    intro i
    exact ⟨0, by simp⟩
  let s : ℝ := (3 : ℝ) ^ m
  have hs : s = (3 : ℝ) ^ M.val := zpow_natCast _ _
  let f' := f.restrict (closure (openCube (0 : Vec d) s))
  let a : Ioi (0 : ℝ) := ⟨s, zpow_pos zero_lt_three m⟩
  let b : Ioi (0 : ℝ) := ⟨(3 : ℝ) ^ M.val, pow_pos zero_lt_three M.val⟩
  let S (r : Ioi (0 : ℝ)) := ∃! u,
    Interfaces.Gridselect.isZeroKilledResolvent hd hg j 0 r.2 lam
      (Viscous.restrictCubeContinuous 0 r.1 f) u
  have ha : S a := SelectionGrid.zeroKilledResolventExistsUnique hd hg P Acc hcc j hj m 0 hz lam f'
  have hab : a = b := Subtype.ext hs
  have hb : S b := (congrArg S hab).mp ha
  exact hb

/-- The selected killed resolvent exists uniquely and has the occupation representation. -/
theorem occupationModulusIStmt_cond : occupationModulusIStmt := by
  intro d hd' hd gamma hg P Acc Astar hA L hL hcc hsub j x M hx lam hlam f hf
  obtain ⟨u, hu, huniq⟩ := occupation_existsUnique_zeroKilled hd hg hcc
    ⟨j.1, hA j.2⟩ (hsub j.2) M ⟨lam, hlam⟩ f
  exact ⟨u, ⟨hu, killedIdentificationStmt_cond d hd gamma hg Astar hA L hL
    j x M hx lam hlam f hf u hu⟩, fun v hv => huniq v hv.1⟩

end SpontaneousStochasticity.Occupation
