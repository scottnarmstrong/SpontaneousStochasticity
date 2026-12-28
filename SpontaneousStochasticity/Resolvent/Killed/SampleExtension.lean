module

public import SpontaneousStochasticity.Resolvent.Killed.Iterated
public import SpontaneousStochasticity.Resolvent.Killed.SampleMeasurability
import SpontaneousStochasticity.Resolvent.Killed.Stream
import SpontaneousStochasticity.Model.OmegaReg.Measurable
import Mathlib.Analysis.Matrix.MeasurableSpace
import Mathlib.Topology.Compactness.LocallyCompact

/-!
# Zero extension of the measurable sample families

The resolvent and its iterates use the zero convention outside the regularity
event. Restricting the anchored stream to the closed cube gives a measurable
continuous-function-valued map.
-/

public section

namespace SpontaneousStochasticity.Resolvent

open Algsuperdiff.Frozen.Assumptions Homogenization MeasureTheory
open DivergenceFormProcess.Form
open scoped ENNReal

variable {d : ℕ} {gamma lam : ℝ}

/-- Use zero for samples outside the regularity event. -/
@[expose] noncomputable def killedExtendRegular {P Y : Type*} [Zero Y]
    (F : OmegaReg d gamma × P → Y) (p : ShellSequence d × P) : Y :=
  open Classical in
  if hj : p.1 ∈ OmegaReg d gamma then F (⟨p.1, hj⟩, p.2) else 0

private theorem killed_measurable_zero_extension {P Y : Type*}
    [MeasurableSpace P] [MeasurableSpace Y] [Zero Y] {F : OmegaReg d gamma × P → Y}
    (hF : Measurable F) : Measurable (killedExtendRegular F) := by
  classical
  let S : Set (ShellSequence d × P) := Prod.fst ⁻¹' OmegaReg d gamma
  have hm : MeasurableSet S := measurable_fst (Model.omegaReg_measurableSet gamma)
  have hj : Measurable (fun p : S => (⟨p.1.1, p.property⟩ : OmegaReg d gamma)) :=
    (measurable_fst.comp measurable_subtype_coe).subtype_mk
  exact Measurable.dite
    (hF.comp (hj.prodMk (measurable_snd.comp measurable_subtype_coe))) measurable_const hm

/-- The restriction of the anchored sample stream as a continuous map. -/
noncomputable def killedAnchoredStreamOnClosure
    (hgamma : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32) (z : Vec d) (r : ℝ) (j : OmegaReg d gamma) :
    C(closure (openCube z r), Mat d) :=
  ⟨fun x => anchoredStream hgamma j x,
    (killed_anchoredStream_continuous hgamma j).comp continuous_subtype_val⟩

theorem killedAnchoredStreamOnClosure_measurable
    (hgamma : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32) (z : Vec d) (r : ℝ) :
    Measurable (killedAnchoredStreamOnClosure hgamma z r) := by
  let : LocallyCompactSpace (closure (openCube z r)) := isClosed_closure.locallyCompactSpace
  let : SecondCountableTopology (Mat d) :=
    inferInstanceAs (SecondCountableTopology (Fin d → Fin d → ℝ))
  apply ContinuousMap.measurable_iff_eval.2
  intro x
  simpa only [killedAnchoredStreamOnClosure, ContinuousMap.coe_mk] using
    killed_anchoredStream_measurable_eval hgamma (x : Vec d)

variable [NeZero d]

/-- Joint adjoint solution measurability on the full shell space, including
the zero convention off the regularity event. -/
theorem killedResolventOnSamples_adjoint_measurable
    (hgamma : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32) (z : Vec d) (r : ℝ) (hlam : 0 ≤ lam) :
    Measurable (fun p : ShellSequence d × Set.Ioi (0 : ℝ) × ScalarL2 (openCube z r) =>
      killedResolventOnSamples hgamma (ShellField.negateSequence p.1) z r p.2.1.property hlam p.2.2) := by
  let P := ShellSequence d × Set.Ioi (0 : ℝ) × ScalarL2 (openCube z r)
  let N (p : P) : P := (ShellField.negateSequence p.1, p.2)
  have hN : Measurable N := (ShellField.measurable_negateSequence.comp measurable_fst).prodMk
    measurable_snd
  let R (p : P) := killedResolventOnSamples hgamma p.1 z r p.2.1.property hlam p.2.2
  have hR : Measurable R := killedResolventOnSamples_measurable hgamma z r hlam
  change Measurable (R ∘ N)
  exact hR.comp hN

/-- The continuous representative with the full-sample zero convention. -/
@[expose] noncomputable def killedResolventRepOnSamples (hd : 2 ≤ d)
    (hgamma : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32) (j : ShellSequence d)
    (z : Vec d) {r : ℝ} (hr : 0 < r) (nu : Set.Ioi (0 : ℝ)) (hlam : 0 ≤ lam)
    (f : KilledBoundedLoad (openCube z r)) (x : closure (openCube z r)) : ℝ :=
  killedExtendRegular
    (fun p : OmegaReg d gamma × (Set.Ioi (0 : ℝ) × KilledBoundedLoad (openCube z r)) ×
        closure (openCube z r) =>
      killedResolventRep hd hgamma p.1 z hr p.2.1.1.property hlam p.2.1.2.1 p.2.1.2.property p.2.2)
    (j, (nu, f), x)

/-- Joint measurability with the zero extension used for path-law tests. -/
theorem killedResolventRepOnSamples_measurable_eval (hd : 2 ≤ d)
    (hgamma : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32) (z : Vec d) {r : ℝ}
    (hr : 0 < r) (hlam : 0 ≤ lam) :
    Measurable (fun p : ShellSequence d ×
        (Set.Ioi (0 : ℝ) × KilledBoundedLoad (openCube z r)) × closure (openCube z r) =>
      killedResolventRepOnSamples hd hgamma p.1 z hr p.2.1.1 hlam p.2.1.2 p.2.2) := by
  let Q := openCube z r
  let P := OmegaReg d gamma × (Set.Ioi (0 : ℝ) × KilledBoundedLoad Q) × closure Q
  let A (p : P) : (OmegaReg d gamma × Set.Ioi (0 : ℝ) × KilledBoundedLoad Q) × closure Q :=
    ((p.1, p.2.1), p.2.2)
  have hA : Measurable A := (measurable_fst.prodMk (measurable_fst.comp measurable_snd)).prodMk
    (measurable_snd.comp measurable_snd)
  let R (p : P) :=
    killedResolventRep hd hgamma p.1 z hr p.2.1.1.property hlam p.2.1.2.1 p.2.1.2.property p.2.2
  let E (p : (OmegaReg d gamma × Set.Ioi (0 : ℝ) × KilledBoundedLoad Q) × closure Q) :=
    killedResolventRep hd hgamma p.1.1 z hr p.1.2.1.property hlam p.1.2.2.1 p.1.2.2.property p.2
  have hE : Measurable E := killedResolventRep_measurable_eval hd hgamma z hr hlam
  have hR : Measurable R := by
    change Measurable (E ∘ A)
    exact hE.comp hA
  change Measurable (killedExtendRegular R)
  exact killed_measurable_zero_extension hR

/-- The iterated Sobolev class has the same zero extension. -/
@[expose] noncomputable def killedIteratedResolventOnSamples
    (hgamma : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32) (j : ShellSequence d)
    (z : Vec d) (r : ℝ) (nu lam : Set.Ioi (0 : ℝ))
    (f : KilledBoundedLoad (openCube z r))
    (tail : List (Set.Ioi (0 : ℝ) × KilledBoundedLoad (openCube z r))) :
    ZeroTraceSobolev (openCube z r) :=
  killedExtendRegular
    (fun p : OmegaReg d gamma × Set.Ioi (0 : ℝ) =>
      killedIteratedResolvent hgamma p.1 z r p.2 lam f tail) (j, nu)

theorem killedIteratedResolventOnSamples_measurable
    (hgamma : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32) (z : Vec d) (r : ℝ)
    (lam : Set.Ioi (0 : ℝ)) (f : KilledBoundedLoad (openCube z r))
    (tail : List (Set.Ioi (0 : ℝ) × KilledBoundedLoad (openCube z r))) :
    Measurable (fun p : ShellSequence d × Set.Ioi (0 : ℝ) =>
      killedIteratedResolventOnSamples hgamma p.1 z r p.2 lam f tail) :=
  killed_measurable_zero_extension (killedIteratedResolvent_measurable hgamma z r lam f tail)

/-- The closed-cube representative of an iterate on the full shell space. -/
@[expose] noncomputable def killedIteratedResolventRepOnSamples (hd : 2 ≤ d)
    (hgamma : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32) (j : ShellSequence d)
    (z : Vec d) {r : ℝ} (hr : 0 < r) (nu lam : Set.Ioi (0 : ℝ))
    (f : KilledBoundedLoad (openCube z r))
    (tail : List (Set.Ioi (0 : ℝ) × KilledBoundedLoad (openCube z r)))
    (x : closure (openCube z r)) : ℝ :=
  killedExtendRegular
    (fun p : OmegaReg d gamma × Set.Ioi (0 : ℝ) × closure (openCube z r) =>
      killedIteratedResolventRep hd hgamma p.1 z hr p.2.1 lam f tail p.2.2) (j, nu, x)

theorem killedIteratedResolventRepOnSamples_measurable_eval (hd : 2 ≤ d)
    (hgamma : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32) (z : Vec d) {r : ℝ}
    (hr : 0 < r) (lam : Set.Ioi (0 : ℝ)) (f : KilledBoundedLoad (openCube z r))
    (tail : List (Set.Ioi (0 : ℝ) × KilledBoundedLoad (openCube z r))) :
    Measurable (fun p : ShellSequence d × Set.Ioi (0 : ℝ) × closure (openCube z r) =>
      killedIteratedResolventRepOnSamples hd hgamma p.1 z hr p.2.1 lam f tail p.2.2) := by
  let P := OmegaReg d gamma × Set.Ioi (0 : ℝ) × closure (openCube z r)
  let A (p : P) := ((p.1, p.2.1), p.2.2)
  have hA : Measurable A := (measurable_fst.prodMk (measurable_fst.comp measurable_snd)).prodMk
    (measurable_snd.comp measurable_snd)
  let R (p : P) := killedIteratedResolventRep hd hgamma p.1 z hr p.2.1 lam f tail p.2.2
  let E (p : (OmegaReg d gamma × Set.Ioi (0 : ℝ)) × closure (openCube z r)) :=
    killedIteratedResolventRep hd hgamma p.1.1 z hr p.1.2 lam f tail p.2
  have hE : Measurable E := killedIteratedResolventRep_measurable_eval hd hgamma z hr lam f tail
  have hR : Measurable R := by
    change Measurable (E ∘ A)
    exact hE.comp hA
  change Measurable (killedExtendRegular R)
  exact killed_measurable_zero_extension hR

end SpontaneousStochasticity.Resolvent
