module

public import SpontaneousStochasticity.Blocks.FieldClass
public import SpontaneousStochasticity.Blocks.RetainedSums
public import Algsuperdiff.Section3.Cutoff.Finite
import SpontaneousStochasticity.Shell.WindowIndependence
import SpontaneousStochasticity.Model.OmegaReg.BorelCantelli

/-! # Independence of separated restrictions of retained shell sums

Use a restriction-local version at every observation point. The versions
agree simultaneously on the regularity event, which transfers independence
to the globally stationary version.
-/

public section

namespace SpontaneousStochasticity.Blocks

open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3.Cutoff
open Filter Homogenization Homogenization.Book.Ch02 MeasureTheory ProbabilityTheory

variable {d : ℕ} {gamma cstar : ℝ} {P : ProbabilityMeasure (ShellSequence d)}

private theorem singleton_closure_dense (x : Vec d) :
    DenseRange (Set.inclusion (subset_closure : ({x} : Set (Vec d)) ⊆ closure {x}) ∘
      (fun _ : ℕ => (⟨x, Set.mem_singleton x⟩ : ({x} : Set (Vec d))))) := by
  intro y
  have he : y.1 = x := by simpa only [closure_singleton, Set.mem_singleton_iff] using y.2
  exact subset_closure ⟨0, Subtype.ext he.symm⟩

private noncomputable def retainedShellAt (b : ℤ) (omitted flip : Finset ℤ)
    (j : ShellSequence d) (x : Vec d) : Mat d :=
  let : CompactSpace (closure ({x} : Set (Vec d))) :=
    isCompact_iff_compactSpace.1 isCompact_closure_singleton
  localRetainedShellSum {x} b omitted flip j ⟨x, subset_closure (Set.mem_singleton x)⟩

private theorem retainedShellAt_measurable (b : ℤ) (omitted flip : Finset ℤ)
    {U : Set (Vec d)} {x : Vec d} (hx : x ∈ U) :
    @Measurable (ShellSequence d) (Mat d) (Shell.lowerSigma b U) _
      (fun j => retainedShellAt b omitted flip j x) := by
  let : CompactSpace (closure ({x} : Set (Vec d))) :=
    isCompact_iff_compactSpace.1 isCompact_closure_singleton
  let I := {k : ℤ | k ≤ b ∧ k ∉ omitted}
  have hm := measurable_localRetainedShellSum (singleton_closure_dense x) b omitted flip
  have hev : Measurable (fun f : C(closure ({x} : Set (Vec d)), Mat d) =>
      f ⟨x, subset_closure (Set.mem_singleton x)⟩) := (continuous_eval_const _).measurable
  have hm' : @Measurable (ShellSequence d) (Mat d) (Shell.restrictionSigma I {x}) _
      (fun j => retainedShellAt b omitted flip j x) := hev.comp hm
  exact hm'.mono (Shell.restrictionSigma_mono (fun _ hk => hk.1) (Set.singleton_subset_iff.mpr hx)) le_rfl

private theorem retainedShellAt_eq_of_omegaReg (hg : 0 < gamma) (b : ℤ) (omitted flip : Finset ℤ)
    (j : OmegaReg d gamma) (x : Vec d) :
    retainedShellAt b omitted flip j.1 x = retainedShellSum b omitted flip j.1 x := by
  unfold retainedShellAt
  rw [localRetainedShellSum_eq_restrict hg j]
  rfl

/-- Global retained sums have independent restrictions in two separated
windows under the shell law, including arbitrary finite omissions or flips. -/
theorem retainedShellSum_restriction_indep (hP : ShellLaw d gamma cstar P) (b : ℤ)
    (omitted flip : Finset ℤ) {U V : Set (Vec d)}
    (hsep : ∀ x ∈ U, ∀ y ∈ V, Real.sqrt (d : ℝ) * (3 : ℝ) ^ b ≤ vecNorm (x - y)) :
    Indep (skewRestrictionSigma (fun j x => retainedShellSum b omitted flip j x) U)
      (skewRestrictionSigma (fun j x => retainedShellSum b omitted flip j x) V) P.toMeasure := by
  let R (W : Set (Vec d)) (j : ShellSequence d) (x : W) := retainedShellAt b omitted flip j x.1
  let S (W : Set (Vec d)) (j : ShellSequence d) (x : W) := retainedShellSum b omitted flip j x.1
  have hm (W : Set (Vec d)) : @Measurable (ShellSequence d) (W → Mat d) (Shell.lowerSigma b W) _
      (R W) := by
    let : MeasurableSpace (ShellSequence d) := Shell.lowerSigma b W
    exact Measurable.of_eval fun x => retainedShellAt_measurable b omitted flip x.2
  have hI := Shell.indep_lowerSigma_of_separated hP b
    (fun {_ _} hx hy => hsep _ hx _ hy)
  have hi : IndepFun (R U) (R V) P.toMeasure :=
    (IndepFun_iff_Indep _ _ _).mpr
      (indep_of_indep_of_le_right (indep_of_indep_of_le_left hI (hm U).comap_le) (hm V).comap_le)
  have hg : 0 < gamma := by
    obtain ⟨h, _, _, _, _, _⟩ := hP
    exact h.gamma_pos
  have hreg : ∀ᵐ j ∂P.toMeasure, j ∈ OmegaReg d gamma :=
    (mem_ae_iff_prob_eq_one (Model.omegaReg_measurableSet gamma)).mpr
      (Model.omegaReg_measure_eq_one P hP)
  have hRS (W : Set (Vec d)) : R W =ᵐ[P.toMeasure] S W :=
    hreg.mono fun j hj => funext fun x => retainedShellAt_eq_of_omegaReg hg b omitted flip ⟨j, hj⟩ x.1
  exact (IndepFun_iff_Indep (S U) (S V) _).mp (hi.congr (hRS U) (hRS V))

/-- The finite increment restricted to a window is measurable using only
the shells through any upper bound on its indices. -/
theorem finiteShellIncrement_restriction_measurable (a b r : ℤ) (hb : b ≤ r)
    (U : Set (Vec d)) :
    @Measurable (ShellSequence d) (U → Mat d) (Shell.lowerSigma r U) _
      (fun j x => finiteShellIncrement j a b x.1) := by
  let : MeasurableSpace (ShellSequence d) := Shell.lowerSigma r U
  let : MeasurableAdd₂ (Mat d) := inferInstanceAs (MeasurableAdd₂ (Fin d → Fin d → ℝ))
  refine Measurable.of_eval fun x => ?_
  simp only [finiteShellIncrement_apply]
  apply Finset.measurable_sum
  intro k hk
  rw [measurable_iff_comap_le]
  rw [Shell.lowerSigma, Shell.restrictionSigma_eq_iSup]
  exact le_iSup_of_le k (le_iSup_of_le ((Finset.mem_Ioc.mp hk).2.trans hb)
    (le_iSup_of_le x.1 (le_iSup_of_le x.2 le_rfl)))

/-- The range bound for the finite increment with largest allowed index `r`. -/
theorem finiteShellIncrement_restriction_indep (hP : ShellLaw d gamma cstar P)
    (a b r : ℤ) (hb : b ≤ r) {U V : Set (Vec d)}
    (hsep : ∀ x ∈ U, ∀ y ∈ V, Real.sqrt (d : ℝ) * (3 : ℝ) ^ r ≤ vecNorm (x - y)) :
    Indep (skewRestrictionSigma (fun j x => finiteShellIncrement j a b x) U)
      (skewRestrictionSigma (fun j x => finiteShellIncrement j a b x) V) P.toMeasure := by
  have h := Shell.indep_lowerSigma_of_separated hP r
    (fun {_ _} hx hy => hsep _ hx _ hy)
  exact indep_of_indep_of_le_right
    (indep_of_indep_of_le_left h (finiteShellIncrement_restriction_measurable a b r hb U).comap_le)
    (finiteShellIncrement_restriction_measurable a b r hb V).comap_le

end SpontaneousStochasticity.Blocks
