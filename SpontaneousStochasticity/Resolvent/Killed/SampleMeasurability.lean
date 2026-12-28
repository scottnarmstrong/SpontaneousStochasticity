module

public import SpontaneousStochasticity.Resolvent.Killed.MeasurableClass
public import Algsuperdiff.Assumptions.ShellField.SequenceLaw
public import SpontaneousStochasticity.Model.OmegaReg.Invariance
import SpontaneousStochasticity.Model.OmegaReg.Measurable

/-!
# Measurable adjoints and pairings

Negating every shell preserves the regularity event and gives the adjoint
coefficient. The sample resolvent extends measurably by zero.
-/

public section

namespace SpontaneousStochasticity.Resolvent

open Algsuperdiff.Frozen.Assumptions
open DivergenceFormProcess.Form Homogenization MeasureTheory
open ZeroTraceSobolev
open scoped Matrix.Norms.Elementwise RealInnerProductSpace

variable {d : ℕ} {gamma lam : ℝ}

/-- Negate the shell sequence within the regularity event. -/
@[expose] noncomputable def killedNegateSample (j : OmegaReg d gamma) : OmegaReg d gamma :=
  ⟨ShellField.negateSequence j.1, (Model.omegaReg_signInvariant j.1).2 j.2⟩

theorem killedNegateSample_measurable : Measurable (killedNegateSample (d := d) (gamma := gamma)) :=
  (ShellField.measurable_negateSequence.comp measurable_subtype_coe).subtype_mk

theorem killed_anchoredStream_negate (hgamma : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32)
    (j : OmegaReg d gamma) (x : Vec d) :
    anchoredStream hgamma (killedNegateSample j) x = -anchoredStream hgamma j x := by
  have hs (A B : Mat d) : -A - -B = -(A - B) := by abel
  simp only [anchoredStream, killedNegateSample, ShellField.negateSequence,
    ShellField.negate_apply, hs, tsum_neg, neg_add]

variable [NeZero d]

/-- The reversed-sample class is the weak representative of the adjoint. -/
theorem killedResolvent_negate_weak (hgamma : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32)
    (j : OmegaReg d gamma) (z : Vec d) (r : ℝ) {nu : ℝ} (hnu : 0 < nu) (hlam : 0 ≤ lam)
    (g : ScalarL2 (openCube z r)) :
    IsAlphaShiftedWeakSolution (fun x => nu • (1 : Mat d) - anchoredStream hgamma j x)
      (openCube z r) lam g (killedResolvent hgamma (killedNegateSample j) z r hnu hlam g) := by
  have hw := (killedResolvent_weak_iff hgamma (killedNegateSample j) z r hnu hlam g _).2 rfl
  simpa only [killed_anchoredStream_negate, sub_eq_add_neg] using hw

/-- Adjoint values, including their weak gradients, are jointly measurable in
the sample, the positive viscosity and the adjoint load. -/
theorem killedResolvent_adjoint_measurable (hgamma : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32)
    (z : Vec d) (r : ℝ) (hlam : 0 ≤ lam) :
    Measurable (fun p : OmegaReg d gamma × Set.Ioi (0 : ℝ) × ScalarL2 (openCube z r) =>
      killedResolvent hgamma (killedNegateSample p.1) z r p.2.1.property hlam p.2.2) := by
  let P := OmegaReg d gamma × Set.Ioi (0 : ℝ) × ScalarL2 (openCube z r)
  let N (p : P) : P := (killedNegateSample p.1, p.2)
  have hn : Measurable N := by
    have hm : Measurable (fun p : P => killedNegateSample p.1) :=
      killedNegateSample_measurable.comp measurable_fst
    exact hm.prodMk measurable_snd
  let R (p : P) := killedResolvent hgamma p.1 z r p.2.1.property hlam p.2.2
  change Measurable (R ∘ N)
  have hr : Measurable R := killedResolvent_measurable hgamma z r hlam
  exact hr.comp hn

theorem killedResolventOnSamples_measurable
    (hgamma : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32) (z : Vec d) (r : ℝ) (hlam : 0 ≤ lam) :
    Measurable (fun p : ShellSequence d × Set.Ioi (0 : ℝ) × ScalarL2 (openCube z r) =>
      killedResolventOnSamples hgamma p.1 z r p.2.1.property hlam p.2.2) := by
  classical
  let S : Set (ShellSequence d × Set.Ioi (0 : ℝ) × ScalarL2 (openCube z r)) :=
    Prod.fst ⁻¹' OmegaReg d gamma
  have hm : MeasurableSet S := measurable_fst (Model.omegaReg_measurableSet gamma)
  have hj : Measurable (fun p : S => (⟨p.1.1, p.property⟩ : OmegaReg d gamma)) :=
    (measurable_fst.comp measurable_subtype_coe).subtype_mk
  have hp := (killedResolvent_measurable hgamma z r hlam).comp
    (hj.prodMk (measurable_snd.comp measurable_subtype_coe))
  exact Measurable.dite hp measurable_const hm

/-- The scalar and gradient pairings are jointly measurable. -/
theorem killedResolvent_pairings_measurable
    (hgamma : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32) (z : Vec d) (r : ℝ) (hlam : 0 ≤ lam)
    (f g : ScalarL2 (openCube z r)) :
    (Measurable (fun p : OmegaReg d gamma × Set.Ioi (0 : ℝ) =>
      inner ℝ g (toL2 (killedResolvent hgamma p.1 z r p.2.property hlam f)))) ∧
    (Measurable (fun p : OmegaReg d gamma × Set.Ioi (0 : ℝ) =>
      inner ℝ (gradient (killedResolvent hgamma (killedNegateSample p.1)
        z r p.2.property hlam g)) (gradient (killedResolvent hgamma p.1
          z r p.2.property hlam f)))) := by
  have hf := (killedResolvent_measurable hgamma z r hlam).comp
    (measurable_fst.prodMk (measurable_snd.prodMk (measurable_const (a := f))))
  have hg := (killedResolvent_adjoint_measurable hgamma z r hlam).comp
    (measurable_fst.prodMk (measurable_snd.prodMk (measurable_const (a := g))))
  exact ⟨(continuous_inner (𝕜 := ℝ)).measurable.comp
      (measurable_const.prodMk (toL2.continuous.measurable.comp hf)),
    (continuous_inner (𝕜 := ℝ)).measurable.comp
      ((gradient.continuous.measurable.comp hg).prodMk (gradient.continuous.measurable.comp hf))⟩

end SpontaneousStochasticity.Resolvent
